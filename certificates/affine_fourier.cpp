// Exact-integer adaptive clopen-partition verifier for the coupled (Z/2^k x Z/5^p x [0,1))
// affine Fourier transfer operator on Z_5^* / {+-1}.
//
// Build: g++ -O3 -std=c++17 -fopenmp affine_fourier.cpp -o affine_fourier
// Run:   OMP_NUM_THREADS=32 ./affine_fourier ETA_NUM ETA_DEN
// Example (certify eta <= 16835/10000 = 1.6835, breaking theta < 0.9100):
//        OMP_NUM_THREADS=32 ./affine_fourier 16835 10000

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = unsigned __int128;

constexpr u64 SCALE = 10000000ULL;                  // 10^7
constexpr u64 GUARD = 1000000000000000000ULL;       // 10^18
constexpr u64 COS_PAD = 25ULL;                      // > 1.87e-6 * SCALE (8 cosines * 2.34e-7)

static u64 modinv(u64 a, u64 m) {
    i64 t = 0, newt = 1, r = static_cast<i64>(m), newr = static_cast<i64>(a % m);
    while (newr != 0) {
        i64 q = r / newr;
        i64 tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += static_cast<i64>(m);
    if ((static_cast<u128>(a % m) * static_cast<u64>(t)) % m != 1ULL) {
        throw std::runtime_error("modinv verification failed");
    }
    return static_cast<u64>(t);
}

struct ExactKernel {
    int N;
    u64 c2_pad;
    std::vector<u64> K_end; // size 10*N + 1; K_end[m] >= SCALE * K(m / (10*N))

    explicit ExactKernel(int bins) : N(bins), K_end(10 * bins + 1) {
        // Choose circle = 40*N so circle % 4 == 0 and every endpoint m/(10*N) = (4*m)/circle
        // is an EXACT circle node (zero node-rounding error).
        const u64 circle = 40ULL * static_cast<u64>(N);
        const u64 quarter_n = 10ULL * static_cast<u64>(N);
        std::vector<i64> quarter(quarter_n + 1);
        const u64 denom = 113ULL * circle;
        for (u64 j = 0; j <= quarter_n; ++j) {
            // x = floor(GUARD * (710 * j) / (113 * circle))
            const u64 x = static_cast<u64>((u128(710) * j * GUARD) / denom);
            const u64 x2 = static_cast<u64>((u128(x) * x) / GUARD);
            u64 mag = GUARD;
            i64 total = static_cast<i64>(GUARD);
            for (u64 i = 1; i <= 7; ++i) {
                mag = static_cast<u64>((u128(mag) * x2) / (u128(GUARD) * (2 * i - 1) * (2 * i)));
                if (i % 2 == 1) total -= static_cast<i64>(mag);
                else total += static_cast<i64>(mag);
            }
            // Truncation to SCALE adds at most 1 unit of 1/SCALE.
            quarter[j] = total / static_cast<i64>(GUARD / SCALE);
        }

        auto cos_node = [&](u64 idx) -> i64 {
            idx %= circle;
            if (idx > 2 * quarter_n) idx = circle - idx;
            if (idx > quarter_n) return -quarter[2 * quarter_n - idx];
            return quarter[idx];
        };

        // Sanity check every quarter node against libm cos.
        for (u64 j = 0; j <= quarter_n; ++j) {
            double exact = std::cos(2.0 * M_PI * static_cast<double>(j) / static_cast<double>(circle));
            double approx = static_cast<double>(quarter[j]) / static_cast<double>(SCALE);
            if (std::fabs(exact - approx) > 2.5e-7) {
                throw std::runtime_error("Cosine sanity check failed");
            }
        }

        for (int m = 0; m <= 10 * N; ++m) {
            i64 center = static_cast<i64>(SCALE);
            for (u64 d = 1; d <= 4; ++d) {
                center += 2 * cos_node(4ULL * d * static_cast<u64>(m));
            }
            K_end[m] = static_cast<u64>(std::llabs(center)) + COS_PAD;
        }

        // Exact C^2 linear-convexity pad:
        // |f''(u)| <= 240*pi^2 < 2369, interval width w = 1/(10*N),
        // pad = ceil(SCALE * 2369 / (8 * (10*N)^2)) = ceil(SCALE * 2369 / (800 * N^2)).
        const u128 num = u128(2369) * SCALE;
        const u128 den = u128(800) * static_cast<u64>(N) * static_cast<u64>(N);
        c2_pad = static_cast<u64>((num + den - 1) / den);
    }

    // Certify (L_{5|} 1)(t) <= 105/100 uniformly on [0, 1) using exact integer C^2 enclosure.
    bool verify_div5_suboperator(u64 &best_num_out, u64 &best_den_out) const {
        u64 best_num = 0;
        const u64 den = 10ULL * SCALE;
        for (int i = 0; i < N; ++i) {
            for (int m = 0; m < 5; ++m) {
                const int p1 = m * N + i;
                const int p2 = (m + 5) * N + i;
                const u64 sL = K_end[p1] + K_end[p2];
                const u64 sR = K_end[p1 + 1] + K_end[p2 + 1];
                const u64 val = std::max(sL, sR) + 2ULL * c2_pad;
                if (val > best_num) best_num = val;
            }
        }
        best_num_out = best_num;
        best_den_out = den;
        return u128(best_num) * 100 <= u128(105) * den;
    }
};

struct CertResult {
    bool ok = false;
    double float_rho = 0.0;
    double int_rho = 0.0;
    double c_ratio = 0.0;
};

// Attempt to certify ball beta == beta0 (mod 5^{p+1}) at resolution (k, p, N)
// with target eta <= eta_num / eta_den.
// Floating-point iterations ONLY search for a positive witness vector; certification
// is performed exclusively in exact 128-bit integer arithmetic.
static CertResult try_certify_ball(int k, int p, const ExactKernel &ker, u64 beta,
                                   u64 eta_num, u64 eta_den, int max_iters, bool inner_omp) {
    const int N = ker.N;
    const int S2 = 1 << k;
    const int S2h = S2 >> 1;
    int S5 = 1;
    for (int i = 0; i < p; ++i) S5 *= 5;
    const u64 inv5_2 = modinv(5, static_cast<u64>(S2h));
    const u64 inv2_5 = modinv(2, static_cast<u64>(S5));
    const double eta_target = static_cast<double>(eta_num) / static_cast<double>(eta_den);

    // Precompute float tables for fast witness search (untrusted).
    std::vector<float> k1L(N * 5), k1R(N * 5), k2L(N * 5), k2R(N * 5);
    std::vector<int> i1s(N * 5), i2s(N * 5);
    const double inv10s = 1.0 / (10.0 * static_cast<double>(SCALE));
    const float c2_f = static_cast<float>(static_cast<double>(ker.c2_pad) * inv10s);
    for (int i = 0; i < N; ++i) {
        for (int m = 0; m < 5; ++m) {
            const int p1 = m * N + i;
            const int p2 = (m + 5) * N + i;
            k1L[i * 5 + m] = static_cast<float>(static_cast<double>(ker.K_end[p1]) * inv10s);
            k1R[i * 5 + m] = static_cast<float>(static_cast<double>(ker.K_end[p1 + 1]) * inv10s);
            k2L[i * 5 + m] = static_cast<float>(static_cast<double>(ker.K_end[p2]) * inv10s);
            k2R[i * 5 + m] = static_cast<float>(static_cast<double>(ker.K_end[p2 + 1]) * inv10s);
            i1s[i * 5 + m] = p1 / 10;
            i2s[i * 5 + m] = p2 / 10;
        }
    }

    std::vector<int> nd_arr(S2);
    std::vector<int> ds_arr(S2 * 5);
    std::vector<int> ulow_arr(S2 * 5);
    for (int u = 0; u < S2; ++u) {
        if ((u & 1) == 0) {
            nd_arr[u] = 4;
            int ds[4] = {2, 4, 6, 8};
            for (int id = 0; id < 4; ++id) {
                ds_arr[u * 5 + id] = ds[id];
                const i64 numer = static_cast<i64>(u) - ds[id];
                if (numer % 2 != 0) throw std::runtime_error("parity invariant failed");
                i64 diff = (numer / 2) % S2h;
                if (diff < 0) diff += S2h;
                ulow_arr[u * 5 + id] = static_cast<int>((static_cast<u64>(diff) * inv5_2) % S2h);
            }
        } else {
            nd_arr[u] = 5;
            int ds[5] = {1, 3, 5, 7, 9};
            for (int id = 0; id < 5; ++id) {
                ds_arr[u * 5 + id] = ds[id];
                const i64 numer = static_cast<i64>(u) - ds[id];
                if (numer % 2 != 0) throw std::runtime_error("parity invariant failed");
                i64 diff = (numer / 2) % S2h;
                if (diff < 0) diff += S2h;
                ulow_arr[u * 5 + id] = static_cast<int>((static_cast<u64>(diff) * inv5_2) % S2h);
            }
        }
    }

    const std::size_t sz = static_cast<std::size_t>(S2) * S5 * N;
    const std::size_t szh = static_cast<std::size_t>(S2h) * S5 * N;
    std::vector<float> M(sz, 1.0f), nM(sz), Umax(szh);

    double mx = 1e9, mn = 0.0;
    for (int step = 0; step < max_iters; ++step) {
        #pragma omp parallel for schedule(static) if(inner_omp)
        for (int u = 0; u < S2h; ++u) {
            for (int a = 0; a < S5; ++a) {
                const std::size_t dst = (static_cast<std::size_t>(u) * S5 + a) * N;
                const std::size_t src2 = (static_cast<std::size_t>(u + S2h) * S5 + a) * N;
                for (int i = 0; i < N; ++i) {
                    const float v1 = M[dst + i], v2 = M[src2 + i];
                    Umax[dst + i] = (v1 > v2) ? v1 : v2;
                }
            }
        }
        #pragma omp parallel for schedule(static) if(inner_omp)
        for (int u = 0; u < S2; ++u) {
            const int nd = nd_arr[u];
            const int *ds = &ds_arr[u * 5];
            const int *ulows = &ulow_arr[u * 5];
            for (int a = 0; a < S5; ++a) {
                int m_tab[5], q0_tab[5][5], q1_tab[5][5];
                for (int id = 0; id < nd; ++id) {
                    i64 c0 = (static_cast<i64>(a) - static_cast<i64>(beta) * ds[id]) % 5;
                    if (c0 < 0) c0 += 5;
                    m_tab[id] = static_cast<int>(c0);
                    for (int atop = 0; atop < 5; ++atop) {
                        i64 num0 = static_cast<i64>(a) + static_cast<i64>(atop) * S5
                                   - static_cast<i64>(beta) * ds[id] - c0;
                        i64 quot0 = (num0 / 5) % S5;
                        if (quot0 < 0) quot0 += S5;
                        q0_tab[atop][id] = static_cast<int>((static_cast<u64>(quot0) * inv2_5) % S5);
                        i64 quot1 = ((num0 - 5) / 5) % S5;
                        if (quot1 < 0) quot1 += S5;
                        q1_tab[atop][id] = static_cast<int>((static_cast<u64>(quot1) * inv2_5) % S5);
                    }
                }
                float *out = &nM[(static_cast<std::size_t>(u) * S5 + a) * N];
                for (int i = 0; i < N; ++i) {
                    float best = 0.0f;
                    const float *k1l = &k1L[i * 5], *k1r = &k1R[i * 5];
                    const float *k2l = &k2L[i * 5], *k2r = &k2R[i * 5];
                    const int *i1i = &i1s[i * 5], *i2i = &i2s[i * 5];
                    for (int atop = 0; atop < 5; ++atop) {
                        float sL = 0.0f, sR = 0.0f, sW = 0.0f;
                        for (int id = 0; id < nd; ++id) {
                            const int m = m_tab[id], ul = ulows[id];
                            const float w1 = Umax[(static_cast<std::size_t>(ul) * S5 + q0_tab[atop][id]) * N + i1i[m]];
                            const float w2 = Umax[(static_cast<std::size_t>(ul) * S5 + q1_tab[atop][id]) * N + i2i[m]];
                            sL += k1l[m] * w1 + k2l[m] * w2;
                            sR += k1r[m] * w1 + k2r[m] * w2;
                            sW += w1 + w2;
                        }
                        const float val = ((sL > sR) ? sL : sR) + c2_f * sW;
                        if (val > best) best = val;
                    }
                    out[i] = best;
                }
            }
        }
        mx = 0.0; mn = 1e30;
        #pragma omp parallel for reduction(max:mx) reduction(min:mn) if(inner_omp)
        for (std::size_t idx = 0; idx < sz; ++idx) {
            const double r = static_cast<double>(nM[idx]) / static_cast<double>(M[idx]);
            if (r > mx) mx = r;
            if (r < mn) mn = r;
        }
        if (mx < eta_target - 8e-5 && step >= 6) {
            break;
        }
        if (mn > eta_target + 2e-6 && step >= 6) {
            CertResult res;
            res.ok = false;
            res.float_rho = mn;
            return res;
        }
        if (step + 1 < max_iters) {
            const float sc = nM[0];
            #pragma omp parallel for schedule(static) if(inner_omp)
            for (std::size_t idx = 0; idx < sz; ++idx) M[idx] = nM[idx] / sc;
        }
    }

    CertResult res;
    res.float_rho = mx;
    if (mx >= eta_target) {
        res.ok = false;
        return res;
    }

    // Free temporary float arrays before allocating exact integer witness buffers.
    std::vector<float>().swap(nM);
    std::vector<float>().swap(Umax);

    // Quantize witness M to strictly positive 32-bit integers W in [1, 10^7].
    float max_M = 0.0f;
    for (std::size_t idx = 0; idx < sz; ++idx) if (M[idx] > max_M) max_M = M[idx];
    std::vector<u32> W(sz);
    u32 min_W = std::numeric_limits<u32>::max(), max_W = 0;
    const double W_SCALE = 10000000.0;
    for (std::size_t idx = 0; idx < sz; ++idx) {
        i64 v = std::llround((static_cast<double>(M[idx]) / static_cast<double>(max_M)) * W_SCALE);
        if (v < 1) v = 1;
        const u32 vu = static_cast<u32>(v);
        W[idx] = vu;
        if (vu < min_W) min_W = vu;
        if (vu > max_W) max_W = vu;
    }
    std::vector<float>().swap(M);
    res.c_ratio = static_cast<double>(max_W) / static_cast<double>(min_W);

    // EXACT 128-BIT INTEGER CERTIFICATION PASS (no floating point used for pass/fail!).
    std::vector<u32> UmaxI(szh);
    #pragma omp parallel for schedule(static) if(inner_omp)
    for (int u = 0; u < S2h; ++u) {
        for (int a = 0; a < S5; ++a) {
            const std::size_t dst = (static_cast<std::size_t>(u) * S5 + a) * N;
            const std::size_t src2 = (static_cast<std::size_t>(u + S2h) * S5 + a) * N;
            for (int i = 0; i < N; ++i) {
                UmaxI[dst + i] = std::max(W[dst + i], W[src2 + i]);
            }
        }
    }

    const u128 rhs_factor = u128(eta_num) * u128(10) * u128(SCALE);
    int all_ok_int = 1;
    int inv_err = 0;
    double max_int_ratio = 0.0;
    #pragma omp parallel for schedule(static) reduction(&:all_ok_int) reduction(|:inv_err) reduction(max:max_int_ratio) if(inner_omp)
    for (int u = 0; u < S2; ++u) {
        const int nd = nd_arr[u];
        const int *ds = &ds_arr[u * 5];
        const int *ulows = &ulow_arr[u * 5];
        int local_ok = 1;
        int local_err = 0;
        double local_max = 0.0;
        for (int a = 0; a < S5 && local_ok; ++a) {
            int m_tab[5], q0_tab[5][5], q1_tab[5][5];
            for (int id = 0; id < nd; ++id) {
                i64 c0 = (static_cast<i64>(a) - static_cast<i64>(beta) * ds[id]) % 5;
                if (c0 < 0) c0 += 5;
                m_tab[id] = static_cast<int>(c0);
                for (int atop = 0; atop < 5; ++atop) {
                    i64 num0 = static_cast<i64>(a) + static_cast<i64>(atop) * S5
                               - static_cast<i64>(beta) * ds[id] - c0;
                    if (num0 % 5 != 0) local_err = 1;
                    i64 quot0 = (num0 / 5) % S5;
                    if (quot0 < 0) quot0 += S5;
                    q0_tab[atop][id] = static_cast<int>((static_cast<u64>(quot0) * inv2_5) % S5);
                    i64 quot1 = ((num0 - 5) / 5) % S5;
                    if (quot1 < 0) quot1 += S5;
                    q1_tab[atop][id] = static_cast<int>((static_cast<u64>(quot1) * inv2_5) % S5);
                }
            }
            const u32 *w_row = &W[(static_cast<std::size_t>(u) * S5 + a) * N];
            for (int i = 0; i < N && local_ok; ++i) {
                if (w_row[i] < 1U) local_err = 1;
                const u128 rhs = rhs_factor * u128(w_row[i]);
                for (int atop = 0; atop < 5; ++atop) {
                    u128 sL = 0, sR = 0, sW = 0;
                    for (int id = 0; id < nd; ++id) {
                        const int m = m_tab[id], ul = ulows[id];
                        const int p1 = m * N + i;
                        const int p2 = (m + 5) * N + i;
                        const u64 w1 = UmaxI[(static_cast<std::size_t>(ul) * S5 + q0_tab[atop][id]) * N + (p1 / 10)];
                        const u64 w2 = UmaxI[(static_cast<std::size_t>(ul) * S5 + q1_tab[atop][id]) * N + (p2 / 10)];
                        sL += u128(ker.K_end[p1]) * w1 + u128(ker.K_end[p2]) * w2;
                        sR += u128(ker.K_end[p1 + 1]) * w1 + u128(ker.K_end[p2 + 1]) * w2;
                        sW += u128(w1) + u128(w2);
                    }
                    const u128 row_val = (sL > sR ? sL : sR) + u128(ker.c2_pad) * sW;
                    if (row_val * u128(eta_den) > rhs) {
                        local_ok = 0;
                        break;
                    }
                    const double r_d = static_cast<double>(row_val) / (10.0 * static_cast<double>(SCALE) * static_cast<double>(w_row[i]));
                    if (r_d > local_max) local_max = r_d;
                }
            }
        }
        all_ok_int &= local_ok;
        inv_err |= local_err;
        if (local_max > max_int_ratio) max_int_ratio = local_max;
    }
    if (inv_err) throw std::runtime_error("Internal integer invariant failed");
    res.ok = (all_ok_int != 0);
    res.int_rho = max_int_ratio;
    return res;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "usage: affine_fourier ETA_NUM ETA_DEN\n";
        return 2;
    }
    const auto t0 = std::chrono::steady_clock::now();
    const u64 eta_num = std::stoull(argv[1]);
    const u64 eta_den = std::stoull(argv[2]);
    std::cout << std::fixed << std::setprecision(7);
    std::cout << "Target eta <= " << eta_num << "/" << eta_den
              << " = " << (static_cast<double>(eta_num) / eta_den) << "\n";

    const ExactKernel ker64(64);
    const ExactKernel ker128(128);
    const ExactKernel ker256(256);
    const ExactKernel ker512(512);
    const ExactKernel ker1024(1024);

    u64 d5_num = 0, d5_den = 1;
    if (!ker128.verify_div5_suboperator(d5_num, d5_den)) {
        std::cerr << "FAILED div5 suboperator check!\n";
        return 1;
    }
    std::cout << "Certified div-5 suboperator (L_{5|} 1) <= " << d5_num << "/" << d5_den
              << " = " << (static_cast<double>(d5_num) / d5_den) << " <= 1.05\n" << std::flush;

    // Step 1: All 250 root half-balls mod 625 (p = 3) covering Z_5^* / {+-1}.
    std::vector<u64> roots3;
    for (u64 b = 1; b <= 312; ++b) {
        if (b % 5 != 0) roots3.push_back(b);
    }
    if (roots3.size() != 250) return 3;

    std::vector<u64> fail3;
    std::mutex mtx;
    int cert_p3 = 0, cert_p4 = 0, cert_p5 = 0, cert_p6 = 0;
    double global_max_rho = 0.0, global_max_c = 0.0;

    #pragma omp parallel for schedule(dynamic, 1)
    for (std::size_t idx = 0; idx < roots3.size(); ++idx) {
        const u64 b = roots3[idx];
        CertResult r = try_certify_ball(5, 3, ker64, b, eta_num, eta_den, 25, false);
        if (!r.ok) r = try_certify_ball(6, 3, ker128, b, eta_num, eta_den, 28, false);
        if (!r.ok) r = try_certify_ball(7, 3, ker128, b, eta_num, eta_den, 30, false);
        std::lock_guard<std::mutex> lock(mtx);
        if (r.ok) {
            cert_p3++;
            global_max_rho = std::max(global_max_rho, r.int_rho);
            global_max_c = std::max(global_max_c, r.c_ratio);
        } else {
            fail3.push_back(b);
        }
    }
    std::sort(fail3.begin(), fail3.end());
    std::cout << "Level p=3 (mod 625): certified " << cert_p3 << "/250 balls; subdividing "
              << fail3.size() << " balls to p=4 (" << fail3.size() * 5 << " children)\n" << std::flush;

    // Step 2: Subdivide failing p=3 balls to p=4 (mod 3125).
    std::vector<u64> tasks4;
    for (u64 b : fail3) {
        for (u64 t = 0; t < 5; ++t) tasks4.push_back(b + 625ULL * t);
    }
    std::vector<u64> fail4;
    #pragma omp parallel for schedule(dynamic, 1)
    for (std::size_t idx = 0; idx < tasks4.size(); ++idx) {
        const u64 b = tasks4[idx];
        CertResult r = try_certify_ball(6, 4, ker64, b, eta_num, eta_den, 26, false);
        if (!r.ok) r = try_certify_ball(6, 4, ker128, b, eta_num, eta_den, 28, false);
        if (!r.ok) r = try_certify_ball(7, 4, ker128, b, eta_num, eta_den, 30, false);
        if (!r.ok) r = try_certify_ball(8, 4, ker128, b, eta_num, eta_den, 30, false);
        std::lock_guard<std::mutex> lock(mtx);
        if (r.ok) {
            cert_p4++;
            global_max_rho = std::max(global_max_rho, r.int_rho);
            global_max_c = std::max(global_max_c, r.c_ratio);
        } else {
            fail4.push_back(b);
        }
    }
    std::sort(fail4.begin(), fail4.end());
    std::cout << "Level p=4 (mod 3125): certified " << cert_p4 << "/" << tasks4.size()
              << " children; subdividing " << fail4.size() << " balls to p=5 ("
              << fail4.size() * 5 << " children)\n" << std::flush;

    // Step 3: Subdivide failing p=4 balls to p=5 (mod 15625) using inner OpenMP.
    std::vector<u64> tasks5;
    for (u64 b : fail4) {
        for (u64 t = 0; t < 5; ++t) tasks5.push_back(b + 3125ULL * t);
    }
    std::vector<u64> fail5;
    for (std::size_t idx = 0; idx < tasks5.size(); ++idx) {
        const u64 b = tasks5[idx];
        CertResult r = try_certify_ball(6, 5, ker128, b, eta_num, eta_den, 28, true);
        if (!r.ok) r = try_certify_ball(6, 5, ker256, b, eta_num, eta_den, 32, true);
        if (!r.ok) r = try_certify_ball(7, 5, ker128, b, eta_num, eta_den, 30, true);
        if (!r.ok) r = try_certify_ball(7, 5, ker256, b, eta_num, eta_den, 32, true);
        if (!r.ok) r = try_certify_ball(6, 5, ker512, b, eta_num, eta_den, 36, true);
        if (!r.ok) r = try_certify_ball(6, 5, ker1024, b, eta_num, eta_den, 38, true);
        if (!r.ok) r = try_certify_ball(8, 5, ker128, b, eta_num, eta_den, 30, true);
        if (!r.ok) r = try_certify_ball(7, 5, ker512, b, eta_num, eta_den, 36, true);
        if (!r.ok) r = try_certify_ball(9, 5, ker128, b, eta_num, eta_den, 32, true);
        if (r.ok) {
            cert_p5++;
            global_max_rho = std::max(global_max_rho, r.int_rho);
            global_max_c = std::max(global_max_c, r.c_ratio);
        } else {
            fail5.push_back(b);
            std::cout << "  [subdivide p=5 -> p=6] b=" << b << " float_rho=" << r.float_rho << "\n" << std::flush;
        }
    }
    std::cout << "Level p=5 (mod 15625): certified " << cert_p5 << "/" << tasks5.size()
              << " children; subdividing " << fail5.size() << " balls to p=6 ("
              << fail5.size() * 5 << " children)\n" << std::flush;

    // Step 4: Subdivide failing p=5 balls to p=6 (mod 78125) using inner OpenMP.
    std::vector<u64> tasks6;
    for (u64 b : fail5) {
        for (u64 t = 0; t < 5; ++t) tasks6.push_back(b + 15625ULL * t);
    }
    std::vector<u64> fail6;
    for (std::size_t idx = 0; idx < tasks6.size(); ++idx) {
        const u64 b = tasks6[idx];
        CertResult r = try_certify_ball(7, 6, ker64, b, eta_num, eta_den, 28, true);
        if (!r.ok) r = try_certify_ball(7, 6, ker128, b, eta_num, eta_den, 30, true);
        if (!r.ok) r = try_certify_ball(8, 6, ker128, b, eta_num, eta_den, 32, true);
        if (!r.ok) r = try_certify_ball(8, 6, ker256, b, eta_num, eta_den, 34, true);
        if (r.ok) {
            cert_p6++;
            global_max_rho = std::max(global_max_rho, r.int_rho);
            global_max_c = std::max(global_max_c, r.c_ratio);
            std::cout << "  [CERT p=6] b=" << b << " int_rho=" << r.int_rho << "\n" << std::flush;
        } else {
            fail6.push_back(b);
            std::cout << "  [FAIL p=6] b=" << b << " float_rho=" << r.float_rho << "\n" << std::flush;
        }
    }
    std::cout << "Level p=6 (mod 78125): certified " << cert_p6 << "/" << tasks6.size()
              << " children; remaining failures: " << fail6.size() << "\n";

    // Exact Haar measure partition check (in units of 1/125 of a mod-625 ball):
    const u64 total_weight = static_cast<u64>(cert_p3) * 125ULL
                           + static_cast<u64>(cert_p4) * 25ULL
                           + static_cast<u64>(cert_p5) * 5ULL
                           + static_cast<u64>(cert_p6);
    const u64 expected_weight = 250ULL * 125ULL;
    std::cout << "Partition coverage weight: " << total_weight << "/" << expected_weight << "\n";
    if (!fail6.empty() || total_weight != expected_weight) {
        std::cerr << "CERTIFICATION INCOMPLETE for eta <= " << eta_num << "/" << eta_den << "\n";
        return 1;
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double secs = std::chrono::duration<double>(t1 - t0).count();
    const double eta_d = static_cast<double>(eta_num) / static_cast<double>(eta_den);
    const double B_d = std::sqrt(5.0 * eta_d);
    const double a_plus = 61396890.0 / (5.0 * 13643749.0);
    const double a_minus = 61396851.0 / 68218745.0;
    const double theta = std::log(B_d) / std::log(B_d / a_plus);
    const double phase_c = std::log(5.0) / std::log(B_d / a_minus);
    std::cout << "SUCCESS! Full exact-integer certificate over ALL of Z_5^* in " << secs << "s:\n"
              << "  Certified eta <= " << eta_num << "/" << eta_den << " (max verified row ratio = " << global_max_rho << ")\n"
              << "  Max witness condition number C = max(W)/min(W) = " << global_max_c << "\n"
              << "  Implied counting exponent theta = " << theta << "\n"
              << "  Implied long-suffix asymptotic depth c = " << phase_c << " * log_5(X)\n";
    return 0;
}
