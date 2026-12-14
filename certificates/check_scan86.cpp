// Independent exhaustive scan with base-100 bytes and a CRT reconstruction.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp check_scan86.cpp -lgmpxx -lgmp -o check_scan86
#include <gmpxx.h>
#include <immintrin.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Index = unsigned long;
constexpr Index direct_limit = 1536;
constexpr Index segment = 8000003;

mpz_class crt_power(Index n, unsigned places, const mpz_class& five) {
    // n >= places. The answer is zero modulo 2^places.
    const mpz_class two = 2;
    mpz_class out;
    mpz_powm_ui(out.get_mpz_t(), two.get_mpz_t(), n - places, five.get_mpz_t());
    mpz_mul_2exp(out.get_mpz_t(), out.get_mpz_t(), places);
    return out;
}

__m512i as_bytes(mpz_class value) {
    alignas(64) std::array<unsigned char, 64> a{};
    for (auto& b : a)
        b = mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), 100);
    return _mm512_load_si512(a.data());
}

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: check_scan86 FIRST LAST (inclusive)\n"; return 2; }
    const Index first = std::stoul(argv[1]), last = std::stoul(argv[2]);
    if (first > last || last > 10000000000000000UL) return 2;
    alignas(64) std::array<unsigned char, 128> table{};
    for (unsigned d = 0; d < 100; ++d)
        table[d] = (d < 10 || d % 10 == 0) ? 128 : 0;
    const __m512i low = _mm512_load_si512(table.data()), high = _mm512_load_si512(table.data() + 64);
    mpz_class five128, five480;
    mpz_ui_pow_ui(five128.get_mpz_t(), 5, 128);
    mpz_ui_pow_ui(five480.get_mpz_t(), 5, 480);
    std::vector<Index> known;
    for (Index n = first; n < std::min(last + 1, direct_limit); ++n) {
        mpz_class value = 1;
        value <<= n;
        if (value.get_str().find('0') == std::string::npos) known.push_back(n);
    }
    const Index start = std::max(first, direct_limit);
    const Index segments = last < start ? 0 : (last - start) / segment + 1;
    Index checked = std::min(last + 1, start) - first, survivors = 0, sum = 0, checksum = 0;
    unsigned largest = 0;
    Index smallest = 0;
    int failed = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:checked,survivors,sum) reduction(^:checksum) reduction(|:failed)
    for (Index j = 0; j < segments; ++j) {
        const Index from = start + j * segment, end = std::min(last + 1, from + segment);
        __m512i digits = as_bytes(crt_power(from, 128, five128));
        unsigned peak = 0;
        Index peak_n = 0;
        for (Index n = from; n < end; ++n) {
            const auto zero_bytes = _mm512_permutex2var_epi8(low, digits, high);
            if (!_mm512_movepi8_mask(zero_bytes)) {
                ++survivors;
                sum += n;
                checksum ^= n;
                // Above 1920 each of the 480 places is an actual digit, since 2^4 > 10.
                // Use the entire power in the short transition range.
                mpz_class value = 1;
                if (n < 1920) value <<= n;
                else value = crt_power(n, 480, five480);
                unsigned padding = 0;
                for (; padding < 480; ++padding) {
                    if (!value && n < 1920) break;
                    if (mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), 10) == 0) break;
                }
                if (padding < 128 || padding == 480 || (!value && n < 1920)) failed = 1;
                if (padding > peak) { peak = padding; peak_n = n; }
            }
            const __mmask64 carry = _mm512_cmpge_epu8_mask(digits, _mm512_set1_epi8(50));
            const __m512i doubled = _mm512_add_epi8(digits, digits);
            const __m512i reduced = _mm512_mask_sub_epi8(doubled, carry, doubled, _mm512_set1_epi8(100));
            digits = _mm512_mask_add_epi8(reduced, carry << 1, reduced, _mm512_set1_epi8(1));
        }
        checked += end - from;
        if (_mm512_cmpneq_epi8_mask(digits, as_bytes(crt_power(end, 128, five128)))) failed = 1;
        #pragma omp critical
        if (peak > largest || (peak == largest && peak_n < smallest)) { largest = peak; smallest = peak_n; }
    }
    if (checked != last - first + 1) failed = 1;
    std::cout << "interval=[" << first << ',' << last << "] count=" << checked
              << " base100_survivors=" << survivors << " sum_mod_2^64=" << sum
              << " xor=" << checksum << " checked_segment_ends=" << segments
              << "\ndeepest_zero_index_among_survivors=" << largest << " first_attained_at=" << smallest
              << "\nzero_free_exponents=";
    for (auto n : known) std::cout << ' ' << n;
    std::cout << "\nverification=" << (failed ? "UNRESOLVED_OR_FAILED" : "OK") << std::endl;
    return failed;
}
