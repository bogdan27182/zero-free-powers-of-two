"""Certificates 1 (fibre ratios) and 2 (L1 norm), with the algebraic identities of Section 2."""

from fractions import Fraction
import cmath
import math


def verify_fiber_bound(level_target=11):
    """Certify E_j / P_j << a_plus^j and E_j / P_j >> a_minus^j via T f_k on Z_2."""
    counts = [1]
    for level in range(level_target + 1):
        size = len(counts)
        inv5 = pow(5, -1, size)
        lifted = [
            sum(
                counts[((u - d) // 2 * inv5) % size]
                for d in range(1, 10)
                if (u - d) % 2 == 0
            )
            for u in range(2 * size)
        ]
        if level == level_target:
            ratios = [Fraction(v, counts[u % size]) for u, v in enumerate(lifted)]
            lam_min, lam_max = min(ratios), max(ratios)
            a_minus, a_plus = lam_min / 5, lam_max / 5
            assert lam_max == Fraction(61396890, 13643749)
            assert lam_min == Fraction(61396851, 13643749)
            print(
                f"Fiber ratios f_{level+1}/f_{level}: "
                f"min={lam_min} (a_-={float(a_minus):.10f}), "
                f"max={lam_max} (a_+={float(a_plus):.10f})"
            )
            return a_minus, a_plus
        counts = lifted


def build_exact_quarter_cosines(quarter_n, scale=10**7):
    """Return integer approximations floor(scale * cos(2*pi*j / (4*quarter_n))).

    Error budget for each entry j in [0, quarter_n]:
      - Replacing 2*pi by 710/113 on [0, pi/2]: |dx| <= (710/113 - 2*pi)/4 < 1.34e-7.
      - Degree-14 alternating Taylor remainder on [0, 1.6]: <= 1.6^16 / 16! < 1e-10.
      - Integer floor truncation at scale = 10^7: <= 1e-7.
      - Total error per cosine: < 2.35e-7 (< 3 units at scale = 10^7).
    """
    circle = 4 * quarter_n
    G = 10**24
    denom = 113 * circle
    quarter = [0] * (quarter_n + 1)
    for j in range(quarter_n + 1):
        x = (710 * j * G) // denom
        x2 = (x * x) // G
        mag = G
        total = G
        for i in range(1, 8):
            mag = (mag * x2) // (G * (2 * i - 1) * (2 * i))
            if i % 2 == 1:
                total -= mag
            else:
                total += mag
        quarter[j] = (total * scale) // G
    for j in (0, 1, quarter_n // 3, quarter_n // 2, quarter_n):
        true_val = math.cos(2.0 * math.pi * j / circle)
        assert abs(quarter[j] / scale - true_val) < 3e-7
    return quarter


def verify_eigenfunction_fourier_bound(N=10000):
    """Certify ||Ahat_j||_1 = (L^j 1)(0) << rho_0^j via piecewise-constant g > 0."""
    scale = 10**7
    assert (20 * N) % 4 == 0
    quarter_n = 5 * N
    circle = 20 * N
    quarter = build_exact_quarter_cosines(quarter_n, scale=scale)

    def cos_node(idx):
        idx %= circle
        if idx > 2 * quarter_n:
            idx = circle - idx
        if idx > quarter_n:
            return -quarter[2 * quarter_n - idx]
        return quarter[idx]

    lip_pad = (scale * 710 + (113 * N) - 1) // (113 * N)
    cos_pad = 30
    total_pad = lip_pad + cos_pad

    K_bar = [0] * (10 * N)
    for m in range(5 * N):
        idx_base = 2 * m + 1
        center = scale + 2 * sum(cos_node(d * idx_base) for d in range(1, 5))
        val = abs(center) + total_pad
        K_bar[m] = val
        K_bar[10 * N - 1 - m] = val

    w_f = [1.0] * N
    for _ in range(15):
        nw = [0.0] * N
        for i in range(N):
            s = 0.0
            for d in range(10):
                m = d * N + i
                s += K_bar[m] * w_f[m // 10]
            nw[i] = s / (10.0 * scale)
        mean = sum(nw) / N
        w_f = [x / mean for x in nw]

    w_scale = 10**6
    w = [max(1, int(round(x * w_scale))) for x in w_f]
    assert min(w) > 0

    best_num, best_den = 0, 1
    for i in range(N):
        num = sum(K_bar[d * N + i] * w[(d * N + i) // 10] for d in range(10))
        den = 10 * scale * w[i]
        if num * best_den > best_num * den:
            best_num, best_den = num, den

    rho0 = Fraction(best_num, best_den)
    print(f"Piecewise-constant certificate (N={N}): rho_0 = {float(rho0):.10f} ({rho0})")
    assert rho0 < Fraction(18377, 10000)
    return rho0


def verify_exponents(a_minus, a_plus, rho0, eta_affine=Fraction(16978, 10000)):
    """Verify exact rational exponent and phase-threshold inequalities."""
    # 1. Round 1 unsplit Gauss-sum method: theta < 46531/50000 = 0.93062.
    B2_gauss = 5 * rho0 * rho0
    th_gauss = math.log(math.sqrt(float(B2_gauss))) / math.log(math.sqrt(float(B2_gauss)) / float(a_plus))
    Pg, Qg = 46531, 50000
    assert (B2_gauss ** (Qg - Pg)) * (a_plus ** (2 * Pg)) < 1
    print(f"Unsplit Gauss-sum exponent:     theta = {th_gauss:.10f} < {Pg}/{Qg} = {Pg/Qg:.6f}")

    # 2. Round 2 unrestricted split-block (j=2s): theta < 22831/25000 = 0.91324.
    B2_split = 5 * rho0
    th_split = math.log(math.sqrt(float(B2_split))) / math.log(math.sqrt(float(B2_split)) / float(a_plus))
    Ps, Qs = 22831, 25000
    assert (B2_split ** (Qs - Ps)) * (a_plus ** (2 * Ps)) < 1
    print(f"Unrestricted split-block (j=2s): theta = {th_split:.10f} < {Ps}/{Qs} = {Ps/Qs:.6f}")

    # 3. Round 3 coupled affine transfer certificate (affine_fourier.cpp):
    #    Certified div-5 suboperator (L_{5|} 1) <= 105/100 (actual: 100003666/100000000),
    #    and coupled affine rate eta <= eta_affine uniformly on Z_5^*.
    div5_bound = Fraction(105, 100)
    assert a_plus * div5_bound < eta_affine  # geometric convergence over d = 2s - l

    # Exact C^2 constant check: since pi < 355/113, 240*pi^2 < 240*(355/113)^2 < 2369.
    assert 240 * (Fraction(355, 113) ** 2) < 2369

    B2_aff = 5 * eta_affine
    th_aff = math.log(math.sqrt(float(B2_aff))) / math.log(math.sqrt(float(B2_aff)) / float(a_plus))
    # Exact integer checks: theta < P/Q iff (B^2)^(Q-P) * a_+^(2P) < 1
    def assert_theta_lt(B2_frac, a_frac, P, Q):
        lhs = (B2_frac.numerator ** (Q - P)) * (a_frac.numerator ** (2 * P))
        rhs = (B2_frac.denominator ** (Q - P)) * (a_frac.denominator ** (2 * P))
        assert lhs < rhs

    # Clean bound theta < 22758/25000 = 0.91032, and sharp bound theta < 2710/2977 = 0.910312395...
    assert_theta_lt(B2_aff, a_plus, 22758, 25000)
    assert_theta_lt(B2_aff, a_plus, 2710, 2977)

    # Long-suffix asymptotic phase threshold: c = log(5) / log(B / a_minus) > 137/100 = 1.37
    # iff (B^2 / a_minus^2)^137 < 5^200.
    c_aff = math.log(5.0) / math.log(math.sqrt(float(B2_aff)) / float(a_minus))
    ratio_bm = B2_aff / (a_minus * a_minus)
    assert (ratio_bm.numerator ** 137) < (5**200) * (ratio_bm.denominator ** 137)

    # At j = 2*floor((1369/2000)*log_5 X), T_j(I) >> X * a_minus^j >> X^{0.91037} >> X^{0.91032} >> Z(I)
    # iff 5^{1 - 0.91037} * a_minus^{1.369} > 1, i.e., 5^{8963} * a_minus^{136900} > 1 (or at 0.91035: 5^{1793} * a_minus^{27380} > 1).
    assert (5**1793) * (a_minus.numerator ** 27380) > (a_minus.denominator ** 27380)

    print(
        f"Coupled affine transfer (eta <= {eta_affine}):\n"
        f"  counting exponent theta = {th_aff:.10f} < 2710/2977 = {2710/2977:.7f} < 0.91032\n"
        f"  long-suffix phase depth c = {c_aff:.10f} > 137/100 = 1.37\n"
        f"  at j <= 1.369 log_5 X: T_j(I) >> X^0.91035 >> X^0.91032 >> Z(I)"
    )


def verify_dyadic_and_affine_identities():
    """Independently check dyadic Postnikov linearization, 1-step affine recurrence,
    complement symmetry beta <-> -beta, and C^2 linear-convexity enclosure."""
    def K(x):
        return abs(1.0 + 2.0 * sum(math.cos(2.0 * math.pi * d * x) for d in range(1, 5)))

    def ahat_abs(r, h, t):
        p = 1.0
        x = float(h) + t
        for _ in range(r):
            x *= 0.1
            p *= 0.1 * K(x)
        return p

    def gen_words(r, u_mod):
        p2 = 1 << r
        out = []
        def rec(pos, val, p10):
            if pos == r:
                if val % p2 == u_mod % p2:
                    out.append(val)
                return
            for d in range(1, 10):
                nval = val + d * p10
                if (nval - u_mod) % (1 << (pos + 1)) == 0:
                    rec(pos + 1, nval, p10 * 10)
        rec(0, 0, 1)
        return out

    def direct_Mstar(r, u, c_shift, t):
        p5 = 5**r
        p10 = 10**r
        tot = 0.0
        for a in gen_words(r, 0):
            target = (u * pow(a, -1, p5) - c_shift) % p5
            for q in range(1 << r):
                h = target + q * p5
                tot += ahat_abs(r, h, t)
        return tot

    def direct_Fr(r, u, alpha, beta, t):
        p5 = 5**r
        tot = 0.0
        for a in gen_words(r, u):
            target = (alpha - beta * a) % p5
            for q in range(1 << r):
                h = target + q * p5
                tot += ahat_abs(r, h, t)
        return tot

    # 1. Exact second-order Postnikov linearization & dyadic factorization of M_r^*(u, c', t)
    for r in (2, 3, 4):
        r1 = (r + 1) // 2
        r2 = r - r1
        assert 2 * r1 >= r
        p5 = 5**r
        p5_1 = 5**r1
        p5_2 = 5**r2
        p2_1 = 1 << r1
        p2_2 = 1 << r2
        inv5_1_mod2 = pow(p5_1, -1, p2_2)
        inv2_1_mod5 = pow(p2_1, -1, p5_2)
        for u, c_shift, t in ((3, 0, 0.13), (7, 11, 0.41), (19, 4, 0.77)):
            lhs = direct_Mstar(r, u, c_shift, t)
            rhs = 0.0
            for a1 in gen_words(r1, 0):
                u0 = (-(a1 // p2_1) * inv5_1_mod2) % p2_2
                beta = (u * pow(a1, -2, p5_2)) % p5_2
                h1_res = (u * pow(a1, -1, p5_1) - c_shift) % p5_1
                for q1 in range(p2_1):
                    h1 = h1_res + q1 * p5_1
                    # Exact linearization: u*(a1 + 10^{r1}*a2)^{-1} == u*a1^{-1} - 10^{r1}*u*a1^{-2}*a2 (mod 5^r)
                    # Subtract c_shift and h1: 10^{r1}*h2 == u*a1^{-1} - c_shift - h1 - 10^{r1}*beta*a2 (mod 5^r)
                    diff = (u * pow(a1, -1, p5) - c_shift - h1) % p5
                    assert diff % p5_1 == 0
                    alpha = ((diff // p5_1) * inv2_1_mod5) % p5_2
                    t1 = (h1 + t) / (10**r1)
                    rhs += ahat_abs(r1, h1, t) * direct_Fr(r2, u0, alpha, beta, t1)
            assert abs(lhs - rhs) < 1e-11, (r, lhs, rhs)
    print("Dyadic Postnikov linearization & exact factorization of M_r^* verified for r=2,3,4")

    # 2. Exact 1-step affine recurrence & beta <-> -beta complement symmetry for F_r
    for r in (2, 3):
        p2 = 1 << r
        p5 = 5**r
        p2_prev = 1 << (r - 1)
        p5_prev = 5 ** (r - 1)
        inv5_2 = pow(5, -1, p2_prev)
        inv2_5 = pow(2, -1, p5_prev)
        C_r = 10 * (10**r - 1) // 9
        for u, alpha, beta, t in ((0, 7, 13, 0.23), (5, 19, 293, 0.61), (3, 102, 18, 0.87)):
            lhs = direct_Fr(r, u, alpha, beta, t)
            # Complement symmetry: F_r(u, alpha, beta, t) == F_r(C_r - u, alpha - beta*C_r, -beta, t)
            sym = direct_Fr(r, (C_r - u) % p2, (alpha - beta * C_r) % p5, (-beta) % p5, t)
            assert abs(lhs - sym) < 1e-12
            # 1-step recurrence
            ds = (2, 4, 6, 8) if u % 2 == 0 else (1, 3, 5, 7, 9)
            rhs = 0.0
            for d0 in ds:
                u_next = (((u - d0) // 2) * inv5_2) % p2_prev
                c0 = (alpha - beta * d0) % 5
                for h0 in (c0, c0 + 5):
                    num = alpha - beta * d0 - h0
                    assert num % 5 == 0
                    a_next = ((num // 5) * inv2_5) % p5_prev
                    t_next = (h0 + t) / 10.0
                    rhs += 0.1 * K(t_next) * direct_Fr(r - 1, u_next, a_next, beta, t_next)
            assert abs(lhs - rhs) < 1e-12
    print("1-step affine recurrence & exact beta <-> -beta symmetry verified for r=2,3")

    # 3. C^2 linear-convexity enclosure numerical sanity check (including across zeros of f)
    for N in (32, 128):
        w = 1.0 / (10.0 * N)
        pad = 2369.0 * w * w / 8.0
        for m in range(10 * N):
            a = m * w
            b = (m + 1) * w
            Ka, Kb = K(a), K(b)
            for lam in (0.1, 0.25, 0.5, 0.75, 0.9):
                u = (1.0 - lam) * a + lam * b
                assert K(u) <= (1.0 - lam) * Ka + lam * Kb + pad + 1e-15
    print("C^2 linear-convexity enclosure verified across all intervals at N=32,128")

    # 4. Exact lower-conductor d = 2s - l > 0 decomposition check (s=3, d=1, r=2)
    s, d = 3, 1
    r = s - d
    p5_r = 5**r
    p5_d = 5**d
    p2_s = 1 << s
    inv2d = pow(1 << d, -1, p5_r)
    # Exact M_d = max_v f_d(v) for d=1 is 5
    Md = 5
    for gamma in (1, 7, 19):
        # Direct sum over a in S_s and h < 10^s with 5^d | h, (h/5^d)*a == gamma (mod 5^r)
        direct = 0.0
        for a in gen_words(s, 0):
            h_div_res = (gamma * pow(a, -1, p5_r)) % p5_r
            for q in range(p2_s):
                h = p5_d * (h_div_res + q * p5_r)
                direct += ahat_abs(s, h, 0.0)
        # Decomposed upper bound via h = h_low + 10^d * h_high and M_d
        u = (inv2d * gamma) % p5_r
        bound = 0.0
        for q_low in range(1 << d):
            h_low = q_low * p5_d
            c_shift = (inv2d * q_low) % p5_r
            bound += ahat_abs(d, h_low, 0.0) * direct_Mstar(r, u, c_shift, h_low / (10**d))
        bound *= Md
        assert direct <= bound + 1e-11
        # Also verify H_d(0, 0) <= (1.0001)^d
        Hd0 = sum(ahat_abs(d, q_low * p5_d, 0.0) for q_low in range(1 << d))
        assert Hd0 <= 1.0001**d
    print("Lower-conductor d>0 decomposition (s=3, d=1, r=2) verified")


def verify_split_small_groups():
    """Verify the j=2s character-sum bound and sharper fiber multiplicity on j=2,4."""
    def K(x):
        return abs(1.0 + 2.0 * sum(math.cos(2.0 * math.pi * d * x) for d in range(1, 5)))

    def ahat_l1(s):
        m10 = 10**s
        tot = 0.0
        for h in range(m10):
            p = 1.0
            for i in range(1, s + 1):
                p *= K(h / (10**i))
            tot += p
        return tot / m10

    def max_f(k):
        counts = [1]
        for _ in range(k):
            sz = len(counts)
            inv5 = pow(5, -1, sz)
            counts = [
                sum(counts[((u - d) // 2 * inv5) % sz] for d in range(1, 10) if (u - d) % 2 == 0)
                for u in range(2 * sz)
            ]
        return max(counts)

    for s in (1, 2):
        j = 2 * s
        m5 = 5**j
        period = 4 * (5 ** (j - 1))
        pow2 = 1 << j
        good_m = []
        cur = 1
        for m in range(period):
            if "0" not in str(pow2 * cur).zfill(j):
                good_m.append(m)
            cur = (cur * 2) % m5
        l1_s = ahat_l1(s)
        for l in range(s + 1, j + 1):
            pl = 4 * (5 ** (l - 1))
            step = 5 ** (j - l)
            max_S = 0.0
            for kp in range(1, pl):
                if l >= 2 and kp % 5 == 0:
                    continue
                ang = -2.0 * math.pi * (step * kp) / period
                mag = abs(sum(cmath.exp(1j * ang * m) for m in good_m))
                if mag > max_S:
                    max_S = mag
            sharp = max_f(2 * s - l) * (5**s) * l1_s
            crude_b = (5 ** (2 * s - l)) * (5**s) * l1_s
            assert max_S <= sharp + 1e-9 <= crude_b + 1e-9
            print(f"  Small-group check j={j}, l={l}: max|S|={max_S:.4f} <= sharp={sharp:.4f} <= crude={crude_b:.4f}")


if __name__ == "__main__":
    a_minus, a_plus = verify_fiber_bound(11)
    rho0 = verify_eigenfunction_fourier_bound(10000)
    verify_exponents(a_minus, a_plus, rho0)
    verify_dyadic_and_affine_identities()
    verify_split_small_groups()
