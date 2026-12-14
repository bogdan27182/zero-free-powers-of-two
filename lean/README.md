# Lean formalization

Lean 4 (v4.33.1) and Mathlib (`v4.33.1`). There is no `sorry` and no `axiom` declaration.

All proofs depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, with
three exceptions, each a computation too large for the kernel and evaluated by compiled code
through `native_decide`:

- Certificate 4 (affine sums): about `10^9` witness states in `310` balls (`AffineCompute`).
  Theorems 1.1, 1.2, Corollary 2.9, Proposition 2.10 and Certificate 4 depend on it.
- Proposition 5.4: four searches over about `2 · 10^8` nodes (`SparseCompute`).
- The six-digit certificate for `dim_H H` in Theorem 7.1: `10^6` carries (`HCompute`).

Each such check adds one axiom recording the compiled evaluation, for example
`allBallsOk_eq_true._native.native_decide.ax_1_1` for Certificate 4: `#print axioms theorem_1_1`
lists `propext`, `Classical.choice`, `Quot.sound` and the two axioms of Certificate 4. Trusting
them means trusting the Lean compiler.
Certificates 1–3 and every other finite check are evaluated by the kernel (`decide +kernel`).

Four published results are not in Mathlib. They are stated as definitions and enter as explicit
hypotheses of the theorems that use them: `FordBound` and `KMSBound` (Ford's Vinogradov bound and
the Kerr–Mérai–Shparlinski inequality, for Lemma 6.4 and hence Section 6), `BakerBound` (the
Baker–Wüstholz bound, for Corollaries 5.2 and 5.3) and `GMRBound` (the Glasscock–Moreira–Richter
theorem, for the example in Section 7).

## Building

```
lake exe cache get   # download the compiled Mathlib
lake build
```

`lake build` compiles the core-only libraries `AffineCompute`, `SparseCompute` and `HCompute` to
native code (`precompileModules`) and then runs the three computations. Certificate 4 takes about
an hour on 32 cores, Proposition 5.4 about 20 minutes, the `H` certificate a few seconds.

## Status

Numbering follows the paper. All names are in `namespace ZeroFreePowers`.

| Paper | Lean | File | Status |
|---|---|---|---|
| **Section 2** | | | |
| Theorem 1.1: `Z(I) ≤ C X^0.90977` for every interval of `X` exponents | `theorem_1_1` | `Theorem11` | proved (uses `native_decide`) |
| Theorem 1.2: the same bound, with the same constant, for `q 2^n` | `theorem_1_2` | `Theorem11` | proved (uses `native_decide`) |
| Lemma 2.1: order and period of the last digits | `two_pow_modEq_one_iff`, `two_pow_mod_eq_iff` | `Period` | proved |
| Lemma 2.1: every admissible ending occurs in arbitrarily large powers | `exists_two_pow_mod_eq` | `Realization` | proved |
| Inequality (2.1): `Z(I) ≤ 4j + T_j(I')`, and the reduction of Theorem 1.2 | `Zcount_le_Tcount` | `MainTheorem` | proved |
| Section 2.2: the `O(X^0.93454)` bound from Certificate 1 alone | `count_interval_le` | `CountProgression` | proved |
| The Fourier expansion on the period and the kernel bound `min(X, P/(2k))` | `Tcount_le`, `Tcount_ge`, `norm_Gsum_le` | `Fourier`, `Cor29` | proved |
| Lemma 2.2 (conductors), via discrete logarithms base 2 | `dlog`, `ex_dlog_one_add` | `DLog` | proved |
| Digit sums: `|∑_{v ∈ 𝒟^m} e((h+t)v/10^m)| = 10^m W_m(h,t)`; factorization (2.3) | `norm_sum_zfw`, `Wt_add` | `DigitSums` | proved |
| Certificate 1 (fibres): `λ₋ f_11 ≤ f_12 ≤ λ f_11`, hence `f_m ≤ 10^11 λ^m` | `cert_fib`, `fib_le`, `fib_ge` | `Fibres` | proved (kernel) |
| Certificate 2 (`L¹` norm): `∑_z W_m(z,t) ≤ 1050843 · 1.8377^m` | `certRho` | `CertRho` | proved (kernel) |
| Certificate 3 (one residue class): `H_d(0,0) ≤ 1.05^d` | `certH0` | `CertH0` | proved (kernel) |
| Certificate 4 (affine sums): `F_m ≤ 4.602 · 1.6978^m` | `certAffine` | `CertAffine`, `Theorem11`, `AffineCompute` | proved (uses `native_decide`) |
| Bounds for `K`: `K = |P(cos 2πx)|`, Taylor enclosure of `cos`, chord bound from `|f''| ≤ 240π²` | `Kf_eq_poly`, `cos_taylor`, `abs_kf_chord`, `Kf_node_le` | `KBound`, `KNodes` | proved |
| Proposition 2.3 (reduction of a character sum) | `charSum_le` | `CharSum` | proved |
| Lemma 2.4 (continuation), Corollary 2.5, Lemma 2.6 (averaging) | `Mstar_extend`, `Mstar_le_of_le`, `sum_Mstar_le` | `Affine` | proved |
| Proposition 2.7 (summation over frequencies) | `error_le` | `Discrepancy` | proved |
| Corollary 2.9: at least `c X^0.90998` powers with a zero but a clean ending of length `≈ 1.375 log₅ X` | `cor_2_9` | `Cor29`, `Theorem11` | proved (uses `native_decide`) |
| Proposition 2.10: for `5 ∤ d`, at most `C X^0.91032` of the exponents `a + d t`, `t < X`, give powers with at most `c log X` decimal zeros (`c > 0` absolute, `C` uniform in `a, d`) | `prop_2_10` (from `prop_2_10_of`, `count_explicit`, `TcountP_le`) | `PatternWords`, `PatternFib`, `PatternAffine`, `PatternCharSum`, `FourierProg`, `Prop210Disc`, `Prop210Pattern`, `Prop210`, `Prop210Final` | proved (uses `native_decide`, through Certificate 4) |
| Proposition 2.10, ingredients: Certificate 1 with prescribed zeros `f_m ≤ (10^12)^(c+1) λ^m`; Certificate 4 with prescribed zeros `F_m ≤ (100 C_F)^(c+1) η^m`; Lemma 2.4 and Corollary 2.5 with prescribed zeros; Proposition 2.3 with prescribed zeros; the Fourier expansion along a progression | `fibP_le`, `FaffP_le`, `MstarP_extend`, `MstarP_le`, `charSumP_le`, `TcountS_le` | `PatternFib`, `PatternAffine`, `PatternCharSum`, `FourierProg` | proved |
| **Section 3** | | | |
| Definitions: words, zero-free words, allowed, forbidden and minimal forbidden blocks | `ZeroFreeWord`, `Allowed`, `Forbidden`, `MinimalForbidden` | `Basic`, `Doubling` | done |
| Blocks of `2^(N-k)` below the length of a zero-free `2^N` are allowed | `allowed_of_noZeroDigit` | `Width` | proved |
| Theorem 3.2: the longest minimal forbidden word at depth `k ≥ 2` has one more digit than `9 · 2^k` (and two digits at `k = 1`) | `longest_minimalForbidden`, `longest_minimalForbidden_one` | `Width` | proved |
| Theorem 3.2: its parts (closure, `s = r`, sharpness) | `exists_forbidden_window`, `sIndex_eq_rIndex`, `exists_minimalForbidden_sIndex` | `Closure`, `Width` | proved |
| Theorem 3.3 (all three parts) | `allowed_of_lt_rIndex`, `forbidden_rIndex_iff`, `minimalForbidden_iff` | `Doubling`, `Classification` | proved |
| Theorem 3.4: realizing allowed blocks with prescribed carries in actual powers | `realization` | `Realization` | proved |
| Lemma 3.6 (runs of words containing a zero) | `run_length_le` | `Doubling` | proved |
| Lemma 3.7 (equal carries) | `carry_eq_of_zeroFree` | `Closure` | proved |
| Lemma 3.9 (long zero-free words cover all residues modulo `2^(t+h)`) | `exists_covers` | `Covering` | proved |
| Theorem 3.10: forcing, realizability, and each of the `h + 2` deletions | `theorem_3_10` (from `forced_zero`, `realizable`, `deletion_initial`, `deletion_final`, `deletion_nine`) | `Multitime`, `MultitimeDeletion` | proved |
| Section 3.6: periodic endings occur exactly when `2^s ∣ V`; no four complete copies of a block; `2^86` repeats through 86 places but not 87 | `repWord_occurs_iff`, `no_four_copies`, `two_pow_86_repeats` | `Overlaps` | proved |
| Section 3.6: interior blocks agreeing modulo `2^k` force `2^k < 5^j`, attained | `interior_blocks_bound`, `interior_blocks_attained` | `Overlaps` | proved |
| **Section 4** | | | |
| Proposition 4.1: two digits above an ending take each value once; counts 7, 3, 7, 2 | `two_digits_exactly_once`, `two_digits_zero_count` | `Period` | proved |
| Theorem 4.2: a zero among any 25 consecutive terms of an exponent progression | `exists_zero_in_progression` | `Progression` | proved |
| Corollary 4.3: every word of length `h`, and `h` consecutive zeros, within `20 · 10^h` terms | `exists_word_in_progression`, `exists_zeros_in_progression` | `Words` | proved |
| Corollary 4.4: at most `C X^0.93454` zero-free `q 2^(a+dt)`, `t < X` | `count_progression_le` | `CountProgression` | proved (kernel) |
| **Section 5** | | | |
| Theorem 5.1: `K(d) = 13` if `100 ∣ d`, `39` if `4 ∤ d` and `5^37 ∣ d`, `∞` otherwise; `100` is the least degree with a fixed test | `theorem_5_1`, `not_forcesZero_of_lt_100` | `Polynomial`, `PolynomialInfinite` | proved |
| Inequality (5.1): a zero-free `2^n` has `n ≤ T_{w₅(⌊n/4⌋)}` (`T₀ = 32`, `T_{j+1} = 2^{T_j}`), hence `w₅(⌊n/4⌋) ≥ log*₂ n − 4` | `le_tower_of_noZeroDigit` | `Sparse` | proved |
| Proposition 5.4: `n > 86` and `2^n` zero-free give at least 6 nonzero base-5 digits of `⌊n/4⌋`, at least 4 runs in base 5, at least 3 in bases 25 and 125 | `prop_5_4` (from `search_sound`, `prop_5_4_of`) | `Sparse54`, `Prop54`, `SparseCompute` | proved (uses `native_decide`) |
| Corollary 5.2: for `K(d) = ∞`, every `k`-digit leading word `U` and word `V` (`k = ⌊c log A⌋`) occur together with the first zero at place `k + 2`, for some `a ∈ [A, 2A]`, and `a^d` has `k` base-5 ones | `cor_5_2` (from `exists_ending`, `exists_mantissa_poly`, `weyl_bound`, `vdc`, `exists_near_of_weyl`) | `Cor52`, `Cor52Ending`, `Equidist`, `Weyl`, `VanDerCorput`, `Fejer` | proved, assuming the Baker–Wüstholz bound `‖m log₁₀ 2‖ ≥ c m^(-μ)` (`BakerBound`, not in Mathlib) |
| Corollary 5.3: for `P ∈ ℤ[X]` (positive degree and leading coefficient, `P(x) ∈ ℕ` at 5-adic critical points), either a fixed test forces a zero in `2^(4P(a)+r)` or the conclusions of Corollary 5.2 hold with `P(a)` | `cor_5_3` (from `assembly`, `exists_good_point`, `hensel_fill`) | `Cor53`, `Cor53Padic`, `Cor53Hensel` | proved, assuming `BakerBound` |
| **Sections 6–8** | | | |
| Lemma 6.4 (exponential sum on one progression) | `lemma_6_4 : FordBound → KMSBound → Lemma64 κ` | `Lem64Hyp`, `Lem64Poly`, `Lem64Phase`, `Lem64Window`, `Lem64T`, `Lem64Pre`, `Lem64WinProps`, `Lem64Main` | proved, assuming Ford's Theorem 3 (`FordBound`) and Lemma 2.5 of Kerr, Mérai and Shparlinski (`KMSBound`), both in the form used in the paper and neither in Mathlib |
| Theorem 6.1: word frequencies in positions `J+1, …, 2J` outside a fraction `C J exp(-c L/A²)` of each class | `thm_6_1` | `Sec6Fourier`, `Sec6Chernoff`, `Sec6Digits`, `Sec6Window`, `Sec6Class`, `Sec6Thm61` | proved, assuming `Lemma64` |
| Corollary 6.2: word frequencies in the last `L^(3/2-ε)` digits outside a fraction `O(exp(-c L^(2ε)))` | `cor_6_2` | `Sec6Bulk`, `Sec6Cor62` | proved, assuming `Lemma64` |
| Corollary 6.3: at most `B log₅ X` zeros only for a fraction `O(X^(-c/(1+B)²))` of a class, or of a union of classes | `cor_6_3`, `cor_6_3_union` | `Sec6Cor63` | proved, assuming `Lemma64` |
| Theorem 6.5: `r` digits at distinct positions of the remote window (`r log L ≤ c₃ L^(2ε)`) are within `O(exp(-c₄ L^(2ε)))` in total variation of `r` independent uniform digits | `thm_6_5` | `Sec6Smooth`, `Sec6JointPre`, `Sec6JointA`–`Sec6JointD`, `Sec6Thm65Pre`, `Sec6Thm65` | proved, assuming `Lemma64` |
| Corollary 6.6: each moment of the zero count `Y - Jp` in the remote window is that of `Bin(J, 1/10)` up to `O(J^m exp(-c L^(2ε)))`; the fourth moment is `3J²p²q² + Jpq(1 - 6pq) + o(1)` | `cor_6_6`, `binMom_four`, `cor_6_6_fourth` | `Sec6Cor66` | proved, assuming `Lemma64` |
| Corollary 6.6: `(Y - Jp)/√(Jpq)` converges in distribution to `N(0, 1)`, uniformly over intervals and classes | `cor_6_6_gaussian` | `Sec6GaussPre`, `Sec6GaussLaw`, `Sec6Gauss` | proved, assuming `Lemma64` |
| Corollary 6.7: with `J/10^t` in a fixed compact subinterval of `(0, ∞)`, the proportion of a class with no `t` consecutive zeros in the remote window is `exp(-(9/10) J 10^(-t)) + o(1)` | `cor_6_7` | `Sec6RunPre`, `Sec6RunInd`, `Sec6RunMoments`, `Sec6RunCount`, `Sec6Cor67` | proved, assuming `Lemma64` |
| Corollary 6.8: for one prescribed ending (width `m`, residue `W`), digit frequencies in the remote window outside a fraction `O(exp(-c L^(2ε)))`, and the Gaussian limit of the zero count | `cor_6_8_freq`, `cor_6_8_gaussian` | `Sec6Cor68` | proved, assuming `Lemma64`; stated for every ending `W`, which covers each ancestor completion of Theorem 3.4 with each of the 25 extensions of Proposition 4.1 |
| Corollary 6.9: long zero-free blocks in short powers for only `O(X exp(-c √(log X)))` block lengths | `cor_6_9` | `Sec6Cor69` | proved, assuming `Lemma64` (`κ = 1/2`) |
| Theorem 7.1: `dim_H F = log₁₀ 9`, `dim_H G = log₁₀((9+√65)/2)`, also along every progression `n ≡ a (mod q)` | `dimH_setF`, `dimH_setG`, `dimH_setFap`, `dimH_setGap` | `RealSets`, `RealSetsLower` | proved |
| Theorem 7.1: `dim_H H ≤ log₁₀(237870/29349) = 0.908746…` (six-digit certificate) | `dimH_setH_le` | `RealSetsH`, `Theorem71`, `HCompute` | proved (uses `native_decide`) |
| Section 7: `dim_H(F ∩ K) ≤ log₂ φ + log₁₀ 9 - 1` and `dim_H(G ∩ K) ≤ log₂ φ + log₁₀ b - 1` (`K`: no adjacent binary ones) | `dimH_setF_inter_K_le`, `dimH_setG_inter_K_le` | `RealSetsGMR` | proved, assuming the Glasscock–Moreira–Richter intersection theorem (`GMRBound`, not in Mathlib); its hypotheses for the three integer sets are proved |
| Section 8: the only zero-free `2^n` with `n < 1536` are the 36 known ones | `zeroFree_lt_1536_iff` | `SmallExceptions` | proved (kernel) |
| Section 8: the searches through `10^13` | | | not formalizable in Lean |

The supporting lemma behind Lemma 2.1, Proposition 4.1 and Theorem 4.2 is lifting the exponent
along a progression of exponents (`pow_modEq_one_iff`, `block_injective`, `block_modEq` in
`Powers`).

Proposition 2.10 follows the paper's sketch with two simplifications. Every conductor is treated
with the supremum bound for `M*` (the paper's `b = 0`), so Certificate 2 is not used; and the
frequency weights in one class modulo `5^d` are bounded by `2^d (9/10)^d = 1.8^d` instead of by
Certificate 3, which suffices because `1.8 α / η < 1`. The patterns of zeros are summed with
weights (`∑_Z (y K)^|Z| = (1 + y K)^j`) instead of by binomial coefficients. The exponent is set
by `s = ⌊0.685015 log₅ X⌋`, with both terms at most `X^0.910316`
(`prop210_alpha_check`, `prop210_eta_check`, checked by the kernel).

Every Section 6 result is stated with the hypothesis `Lemma64 κ`; composing with `lemma_6_4`
replaces it by `FordBound` and `KMSBound`. In the proof of Lemma 6.4 the paper's `5`-adic
logarithm is replaced by the binomial expansion of `(1 + w)^z` with `w = 2^(P_k) - 1`: the
coefficient of `z^t` modulo `5^γ` is `∑_{j ≥ t} (w^j/j!) s(j, t)`, whose `5`-adic valuation is
`k t - v₅(t!)` because the term `j = t` dominates (`poly_mod`, `b_val`). The paper's window of
degrees `[γ/(k + 5s/4), γ/(k + 3s/4)]` is replaced by `[γ/(k + s), γ/(k + s/2)]`, which gives the
same denominator bounds `P^(t/2) ≤ q_t ≤ P^(3t/2)`.

Section 6 replaces two tools of the paper that are not in Mathlib. The Erdős–Turán inequality is
replaced by the exact finite Fourier expansion of a residue interval modulo `5^j`
(`interval_count_le`): frequencies whose power of five is too large for Lemma 6.4 carry total
Fourier weight `O(j 5^(-J/2))`. The bounded-differences inequality is replaced by a Chernoff bound
proved by counting digit strings (`block_tail`).

In Theorem 6.5 the Fejér smoothing is done on the finite cyclic group `ℤ/5^(p+1)`
(`Sec6Smooth`), with width `25^t` and margin `5^(p+1-t)` at position `p`, and the exponential sums
at the frequencies `M_K` reduce to Lemma 6.4 by splitting off the power of five (`expsum_MK`).
The statement sums the absolute differences over all `10^r` digit words (twice the total variation
distance). For the Gaussian limit in Corollary 6.6 the paper cites the method of moments; the Lean
proof instead compares characteristic functions: a Taylor expansion of `exp(i t Z)` to an even
order `K` (`norm_expRem_le`), the moment comparison for orders up to `K`, an exponential-moment
bound for the binomial model (`binMom_le`), Mathlib's central limit theorem for the binomial model
(`bin_clt`) and Lévy's continuity theorem.

For Corollary 6.7 the event that every start in a set `S` occurs is written as a product of one
factor per position (`hRun`, `prod_hRun`), so Theorem 6.5 compares its class average with the
independent model (`prod_compare`). The binomial moments of the number of starts in the
independent model are bounded above and below (`runE_le`, `runE_ge`); subsets whose starts are
closer than `t + 1` contribute nothing, and there are at most `n t C(n, m - 2)` of them
(`card_not_spread_le`). The Bonferroni inequalities and a Taylor bound for `exp(-Λ)` finish the
proof.
