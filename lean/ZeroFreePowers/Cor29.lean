import ZeroFreePowers.CertAffine

/-!
# Corollary 2.9: many powers whose first zero lies above a long clean ending

Let `j` be the greatest even integer at most `(11/8) log₅ X`. For all sufficiently large `X`, in
every interval of `X` consecutive exponents at least `c X^0.90998` powers of two have a decimal
zero but no zero in their last `j` digits (`cor_2_9`).

The count of exponents with a zero-free ending of length `j` is bounded below by the Fourier
expansion (`Tcount_ge`) and the lower fibre bound of Certificate 1; Theorem 1.1 removes the
zero-free powers.
-/

namespace ZeroFreePowers

open Finset

/-- **The Fourier lower bound for `T_j`.** -/
theorem Tcount_ge {j A L : ℕ} (hj : 1 ≤ j) (hA : j ≤ A) :
    (L : ℝ) * fib j 0 / period j -
      2 / period j * ∑ k ∈ Icc 1 (period j / 2), ‖Gsum (period j) A L k‖ * ‖Phi j k‖ ≤
        (Tcount j A L : ℝ) := by
  set P := period j with hP
  have hP0 : 0 < P := period_pos j
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have heq := Tcount_eq (L := L) hj hA
  rw [← hP, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hP0)] at heq
  have hG0 : Gsum P A L 0 = L := by simp [Gsum, ex_zero]
  have hΦ0 : Phi j 0 = fib j 0 := by
    unfold Phi
    simp [ex_zero, card_phiSet hj]
  rw [hG0, hΦ0, mul_add] at heq
  set z := (1 / P : ℂ) * ∑ k ∈ (range P).erase 0, Gsum P A L k * Phi j k with hz
  have hre : (Tcount j A L : ℝ) = L * fib j 0 / P + z.re := by
    have := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.add_re] at this
    rw [this]
    congr 1
    rw [show (1 / P : ℂ) * (L * fib j 0) = ((L * fib j 0 / P : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hzle : -((1 / P) * ∑ k ∈ (range P).erase 0, ‖Gsum P A L k‖ * ‖Phi j k‖) ≤ z.re := by
    have h1 : -‖z‖ ≤ z.re := by
      have := Complex.abs_re_le_norm z
      have := neg_abs_le z.re
      linarith
    refine le_trans ?_ h1
    apply neg_le_neg
    rw [hz, norm_mul]
    apply mul_le_mul (le_of_eq (by simp)) _ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => norm_mul _ _
  have hsym := sum_erase_zero_le (P := P) (fun k => ‖Gsum P A L k‖ * ‖Phi j k‖)
    (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k hk => by rw [norm_Gsum_sym hP0 hk, norm_Phi_sym hk])
  rw [hre]
  have : (1 / P : ℝ) * ∑ k ∈ (range P).erase 0, ‖Gsum P A L k‖ * ‖Phi j k‖ ≤
      2 / P * ∑ k ∈ Icc 1 (P / 2), ‖Gsum P A L k‖ * ‖Phi j k‖ := by
    rw [show (2 : ℝ) / P = 1 / P * 2 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsym (by positivity)
  linarith

/-! ### The exponents of Corollary 2.9 -/

/-- `(λ₋/5)^1100000 · 5^72016 ≥ 1`, with `λ₋/5 = 61396851/68218745`. -/
theorem cor29_main_check : 68218745 ^ 1100000 ≤ 61396851 ^ 1100000 * 5 ^ 72016 := by
  decide +kernel

/-- `(5η)^1100000 g^600000 ≤ 5^1452032`. -/
theorem cor29_disc_check : 8489 ^ 1100000 * 112829064753 ^ 600000 ≤
    5 ^ 1452032 * (1000 ^ 1100000 * 115821785261 ^ 600000) := by decide +kernel

lemma lamMinus_div_five : lamMinus / 5 = 61396851 / 68218745 := by unfold lamMinus; norm_num

lemma ge_rpow_of_pow_ge {a e : ℝ} (ha : 0 ≤ a) {N : ℕ} (hN : N ≠ 0)
    (h : (5 : ℝ) ^ (e * N) ≤ a ^ N) : (5 : ℝ) ^ e ≤ a := by
  have h5 : ((5 : ℝ) ^ e) ^ N = (5 : ℝ) ^ (e * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact le_of_pow_le_pow_left₀ hN ha (h5 ▸ h)

/-- `(λ₋/5)^(11/8) ≥ 5^(-0.09002)`. -/
lemma lamMinus_rpow_ge : (5 : ℝ) ^ (-(9002 : ℝ) / 100000) ≤ (lamMinus / 5) ^ ((11 : ℝ) / 8) := by
  have hα : 0 < lamMinus / 5 := by rw [lamMinus_div_five]; norm_num
  apply ge_rpow_of_pow_ge (by positivity) (N := 800000) (by norm_num)
  rw [← Real.rpow_natCast ((lamMinus / 5) ^ _), ← Real.rpow_mul hα.le,
    show (11 : ℝ) / 8 * ((800000 : ℕ) : ℝ) = ((1100000 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast,
    show -(9002 : ℝ) / 100000 * ((800000 : ℕ) : ℝ) = -((72016 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, lamMinus_div_five, div_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast cor29_main_check

/-- `(5η)^(11/16) g^(3/8) ≤ 5^0.90752`. -/
lemma cor29_disc_rpow_le :
    (5 * ηc) ^ ((11 : ℝ) / 16) * gc ^ ((3 : ℝ) / 8) ≤ (5 : ℝ) ^ ((90752 : ℝ) / 100000) := by
  have h5η : 0 < 5 * ηc := by rw [five_ηc]; norm_num
  have hg : 0 < gc := by rw [gc_eq]; norm_num
  apply le_rpow_of_pow_le' (N := 1600000) (by norm_num)
  rw [mul_pow, ← Real.rpow_natCast ((5 * ηc) ^ _), ← Real.rpow_mul h5η.le,
    ← Real.rpow_natCast (gc ^ _), ← Real.rpow_mul hg.le,
    show (11 : ℝ) / 16 * ((1600000 : ℕ) : ℝ) = ((1100000 : ℕ) : ℝ) by push_cast; norm_num,
    show (3 : ℝ) / 8 * ((1600000 : ℕ) : ℝ) = ((600000 : ℕ) : ℝ) by push_cast; norm_num,
    show (90752 : ℝ) / 100000 * ((1600000 : ℕ) : ℝ) = ((1452032 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, five_ηc, gc_eq, div_pow, div_pow,
    div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact_mod_cast cor29_disc_check

/-! ### Corollary 2.9 -/

/-- The greatest even integer at most `(11/8) log₅ X`. -/
noncomputable def jOf (X : ℕ) : ℕ := 2 * ⌊(11 / 16 : ℝ) * Real.logb 5 X⌋₊

/-- The number of `t < X` such that `2^(a+t)` has a zero, but none in its last `j` digits. -/
noncomputable def deepCount (j a X : ℕ) : ℕ :=
  ((range X).filter (fun t => ¬ NoZeroDigit (2 ^ (a + t)) ∧ 10 ^ j ≤ 2 ^ (a + t) ∧
    ZeroFreeWord j (2 ^ (a + t) % 10 ^ j))).card

/-- The clean endings, minus the zero-free powers. -/
lemma deepCount_ge {j a X : ℕ} (hj : 1 ≤ j) :
    ∃ A L, j ≤ A ∧ X ≤ L + 4 * j ∧ L ≤ X ∧
      (Tcount j A L : ℤ) - Zcount 1 a X ≤ deepCount j a X := by
  set A := max a (4 * j) with hA
  set L := X - (A - a) with hL
  refine ⟨A, L, by omega, by omega, by omega, ?_⟩
  set S1 := (range X).filter (fun t => 4 * j ≤ a + t ∧ 2 ^ (a + t) % 10 ^ j ∈ Sw j) with hS1
  set Z1 := (range X).filter (fun t => NoZeroDigit (1 * 2 ^ (a + t))) with hZ1
  have hT : Tcount j A L ≤ S1.card := by
    unfold Tcount
    apply Finset.card_le_card_of_injOn (fun i => A + i - a)
    · intro i hi
      simp only [hS1, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [show a + (A + i - a) = A + i by omega]
      exact hi.2
    · intro i _ i' _ h
      simp only at h
      omega
  have hsub : S1 \ Z1 ⊆ (range X).filter (fun t => ¬ NoZeroDigit (2 ^ (a + t)) ∧
      10 ^ j ≤ 2 ^ (a + t) ∧ ZeroFreeWord j (2 ^ (a + t) % 10 ^ j)) := by
    intro t ht
    simp only [hS1, hZ1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, one_mul] at ht ⊢
    obtain ⟨⟨htX, h4, hSw⟩, hz⟩ := ht
    refine ⟨htX, fun h => hz ⟨htX, h⟩, ten_pow_le_two_pow h4, (mem_Sw.1 hSw).1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.le_card_sdiff Z1 S1
  have h3 : (Zcount 1 a X) = Z1.card := rfl
  unfold deepCount
  omega

set_option maxHeartbeats 8000000 in
/-- **Corollary 2.9**, from Theorem 1.1 and the certificates. -/
theorem cor_2_9_of (hA4 : CertAffine (4602 / 1000) ηc) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℕ,
      c * (X : ℝ) ^ (0.90998 : ℝ) ≤ deepCount (jOf X) a X := by
  obtain ⟨C, hC⟩ := theorem_1_2_of_certs hA4 ⟨1050843, by norm_num, certRho⟩ certH0
  have hlam := lam_pos
  have hlm0 : 0 < lamMinus := by unfold lamMinus; norm_num
  have hlm5 : lamMinus / 5 ≤ 1 := by rw [lamMinus_div_five]; norm_num
  have h5η : 1 ≤ 5 * ηc := by rw [five_ηc]; norm_num
  have hg0 : 0 < gc := by rw [gc_eq]; norm_num
  have hg1 : gc ≤ 1 := by rw [gc_eq]; norm_num
  set Kerr : ℝ := 1280 * 10 ^ 22 * 1050843 + 2 * 10 ^ 11 with hKerr
  set Cg := ((gc ^ 4)⁻¹ : ℝ) with hCg
  set Cp := ((1 + 10 ^ 6 : ℝ) ^ 5) with hCp
  set c₁ : ℝ := 5 / 8 * (lamMinus ^ 11)⁻¹ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set E := Kerr * Cp * Cg + max C 0 with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  -- the threshold
  set Y : ℝ := (2 * E / c₁ + 1) ^ ((100000 : ℝ) / 21) with hY
  refine ⟨max (5 ^ 11) ⌈Y⌉₊, fun X hX a => ?_⟩
  have hX11 : 5 ^ 11 ≤ X := le_of_max_le_left hX
  have hXY : Y ≤ X := (Nat.le_ceil Y).trans (by exact_mod_cast le_of_max_le_right hX)
  set Xr : ℝ := (X : ℝ) with hXr
  have hXpos : (0 : ℝ) < Xr := by
    rw [hXr]; have : (1 : ℝ) ≤ 5 ^ 11 := by norm_num
    have : ((5 ^ 11 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX11
    push_cast at this; linarith
  set L := Real.logb 5 Xr with hL
  have h5L : (5 : ℝ) ^ L = Xr := Real.rpow_logb (by norm_num) (by norm_num) hXpos
  have hL11 : 11 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    have : (5 : ℝ) ^ 11 ≤ Xr := by rw [hXr]; exact_mod_cast hX11
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact this
  set s := ⌊(11 / 16 : ℝ) * L⌋₊ with hs
  set ℓ := ⌈L⌉₊ with hℓ
  have hjX : jOf X = 2 * s := rfl
  have hs1 : (s : ℝ) ≤ 11 / 16 * L := Nat.floor_le (by positivity)
  have hs2 : 11 / 16 * L < s + 1 := Nat.lt_floor_add_one _
  have hℓ1' : L ≤ ℓ := Nat.le_ceil L
  have hℓ2' : (ℓ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs6 : 6 ≤ s := by
    have : (6 : ℝ) < s + 1 := by linarith
    have : (5 : ℝ) < s := by linarith
    exact_mod_cast (show (6 : ℝ) ≤ s by
      have h : (5 : ℕ) < s := by exact_mod_cast this
      exact_mod_cast h)
  have hcond1 : s - 1 ≤ ℓ := by
    have : (s : ℝ) ≤ ℓ := by linarith
    have : s ≤ ℓ := by exact_mod_cast this
    omega
  have hcond2 : ℓ ≤ 2 * s - 1 := by
    have h1 : (ℓ : ℝ) + 1 < 2 * s := by linarith
    have h2 : ℓ + 1 < 2 * s := by exact_mod_cast h1
    omega
  have hX5 : Xr ≤ 5 ^ ℓ := by
    rw [← h5L, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ1'
  -- the count
  obtain ⟨A, L', hA, hXL, hLX, hdeep⟩ := deepCount_ge (j := 2 * s) (a := a) (X := X) (by omega)
  have hTge := Tcount_ge (L := L') (by omega : 1 ≤ 2 * s) hA
  have herr := error_le hA4 certRho certH0 (by norm_num) (by norm_num)
    (by rw [ηc]; norm_num) (by rw [ρc]; norm_num) (by norm_num) (by norm_num)
    (by rw [ρc]; norm_num) (by rw [lam, ρc, ηc]; norm_num) (by rw [lam, ρc]; norm_num)
    (A := A) (L := L') (by omega : 1 ≤ s) hcond1 hcond2
    (by have : (L' : ℝ) ≤ X := by exact_mod_cast hLX
        exact this) hX5 hXpos.le
  -- the main term
  have hEfib := fib_ge (2 * s - 11) 0
  rw [show 11 + (2 * s - 11) = 2 * s by omega] at hEfib
  have hP : (period (2 * s) : ℝ) = 4 / 5 * 5 ^ (2 * s) := by
    rw [period_two_mul_eq]
    push_cast
    rw [show (5 : ℝ) ^ (2 * s) = 5 * 5 ^ (2 * s - 1) by rw [← pow_succ']; congr 1; omega]
    ring
  have hlmpow : lamMinus ^ (2 * s - 11) = (lamMinus ^ 11)⁻¹ * lamMinus ^ (2 * s) := by
    rw [show 2 * s = (2 * s - 11) + 11 by omega, pow_add]
    field_simp
    rw [show 2 * s - 11 + 11 - 11 = 2 * s - 11 by omega]
  have hj8 : 8 * (2 * s : ℝ) ≤ Xr := by
    have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 1 / 2) (by norm_num)
    rw [← hL] at h1
    have hsq : Xr ^ ((1 : ℝ) / 2) * Xr ^ ((1 : ℝ) / 2) = Xr := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hsq32 : 32 ≤ Xr ^ ((1 : ℝ) / 2) := by
      have h1024 : (1024 : ℝ) ≤ Xr := by
        have : ((5 ^ 11 : ℕ) : ℝ) ≤ Xr := by rw [hXr]; exact_mod_cast hX11
        push_cast at this
        linarith
      rw [show Xr ^ ((1 : ℝ) / 2) = Real.sqrt Xr from (Real.sqrt_eq_rpow Xr).symm,
        Real.le_sqrt (by norm_num) hXpos.le]
      linarith
    nlinarith
  have hmain : c₁ * Xr ^ (0.90998 : ℝ) ≤ (L' : ℝ) * fib (2 * s) 0 / period (2 * s) := by
    have hL' : Xr / 2 ≤ (L' : ℝ) := by
      have : (X : ℝ) ≤ L' + 4 * (2 * s : ℕ) := by exact_mod_cast hXL
      push_cast at this
      rw [← hXr] at this
      linarith
    have hα : (lamMinus / 5) ^ ((11 : ℝ) / 8 * L) ≤ (lamMinus / 5) ^ (2 * s) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) hlm5
      push_cast; linarith
    have hα2 : Xr ^ (-(9002 : ℝ) / 100000) ≤ (lamMinus / 5) ^ ((11 : ℝ) / 8 * L) := by
      rw [Real.rpow_mul (by positivity)]
      calc Xr ^ (-(9002 : ℝ) / 100000) = ((5 : ℝ) ^ (-(9002 : ℝ) / 100000)) ^ L := by
            rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), h5L]
        _ ≤ ((lamMinus / 5) ^ ((11 : ℝ) / 8)) ^ L :=
            Real.rpow_le_rpow (by positivity) lamMinus_rpow_ge (by linarith)
    have hXe : Xr ^ (0.90998 : ℝ) = Xr * Xr ^ (-(9002 : ℝ) / 100000) := by
      rw [← Real.rpow_one_add' hXpos.le (by norm_num)]; norm_num
    rw [hP, hXe]
    have hfib : lamMinus ^ (2 * s - 11) ≤ (fib (2 * s) 0 : ℝ) := hEfib
    rw [hlmpow] at hfib
    have h55 : (lamMinus / 5) ^ (2 * s) = lamMinus ^ (2 * s) / 5 ^ (2 * s) := div_pow _ _ _
    rw [le_div_iff₀ (by positivity)]
    calc c₁ * (Xr * Xr ^ (-(9002 : ℝ) / 100000)) * (4 / 5 * 5 ^ (2 * s))
        ≤ c₁ * (Xr * (lamMinus / 5) ^ (2 * s)) * (4 / 5 * 5 ^ (2 * s)) := by
          gcongr; exact hα2.trans hα
      _ = (Xr / 2) * ((lamMinus ^ 11)⁻¹ * lamMinus ^ (2 * s)) := by
          rw [hc₁, h55]; field_simp; ring
      _ ≤ (L' : ℝ) * fib (2 * s) 0 := mul_le_mul hL' hfib (by positivity) (by positivity)
  -- the error term
  have herr2 : (1280 * 10 ^ 22 * 1050843 + 2 * 10 ^ 11) * (1 + 2 * (s : ℝ)) ^ 5 * (5 * ηc) ^ s *
      (lam * ρc / (5 * ηc)) ^ (2 * s - 1 - ℓ) ≤ Kerr * Cp * Cg * Xr ^ (0.90977 : ℝ) := by
    rw [← hKerr, show lam * ρc / (5 * ηc) = gc from rfl]
    have hp : (1 + 2 * (s : ℝ)) ^ 5 ≤ Cp * Xr ^ ((1 : ℝ) / 100000) := by
      have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 1 / 500000) (by norm_num)
      rw [← hL] at h1
      have hXε : 1 ≤ Xr ^ ((1 : ℝ) / 500000) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : 1 + 2 * (s : ℝ) ≤ (1 + 10 ^ 6) * Xr ^ ((1 : ℝ) / 500000) := by
        have : (s : ℝ) ≤ L := by linarith
        have h3 : 2 * L ≤ 10 ^ 6 * Xr ^ ((1 : ℝ) / 500000) := by
          rw [div_div_eq_mul_div, div_one] at h1
          linarith
        nlinarith
      calc (1 + 2 * (s : ℝ)) ^ 5 ≤ ((1 + 10 ^ 6) * Xr ^ ((1 : ℝ) / 500000)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h2 5
        _ = Cp * Xr ^ ((1 : ℝ) / 100000) := by
            rw [mul_pow, hCp, ← Real.rpow_natCast (Xr ^ _), ← Real.rpow_mul hXpos.le]
            norm_num
    have hfa : (5 * ηc) ^ s ≤ ((5 * ηc) ^ ((11 : ℝ) / 16)) ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le h5η (by linarith)
    have hcast : ((2 * s - 1 - ℓ : ℕ) : ℝ) = 2 * s - 1 - ℓ := by
      have hm : (2 * s - 1 - ℓ) + ℓ + 1 = 2 * s := by omega
      have : ((2 * s - 1 - ℓ : ℕ) : ℝ) + ℓ + 1 = 2 * s := by exact_mod_cast hm
      linarith
    have hfb : gc ^ (2 * s - 1 - ℓ) ≤ Cg * (gc ^ ((3 : ℝ) / 8)) ^ L := by
      rw [← Real.rpow_natCast, hcast]
      calc gc ^ (2 * (s : ℝ) - 1 - ℓ) ≤ gc ^ ((3 : ℝ) / 8 * L - 4) := by
            apply Real.rpow_le_rpow_of_exponent_ge hg0 hg1
            linarith
        _ = Cg * (gc ^ ((3 : ℝ) / 8)) ^ L := by
            rw [Real.rpow_sub hg0, ← Real.rpow_mul hg0.le, hCg,
              show (gc : ℝ) ^ (4 : ℝ) = gc ^ (4 : ℕ) by norm_cast]
            field_simp
    have hfc : ((5 * ηc) ^ ((11 : ℝ) / 16)) ^ L * (gc ^ ((3 : ℝ) / 8)) ^ L ≤
        Xr ^ ((90752 : ℝ) / 100000) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact rpow_le_of_le_five_rpow (by positivity) cor29_disc_rpow_le (by linarith) h5L
    have hexpo : Xr ^ ((1 : ℝ) / 100000) * Xr ^ ((90752 : ℝ) / 100000) ≤ Xr ^ (0.90977 : ℝ) := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hK0 : 0 ≤ Kerr := by positivity
    calc Kerr * (1 + 2 * (s : ℝ)) ^ 5 * (5 * ηc) ^ s * gc ^ (2 * s - 1 - ℓ)
        ≤ Kerr * (Cp * Xr ^ ((1 : ℝ) / 100000)) * ((5 * ηc) ^ ((11 : ℝ) / 16)) ^ L *
            (Cg * (gc ^ ((3 : ℝ) / 8)) ^ L) := by
          apply mul_le_mul _ hfb (by positivity) (by positivity)
          apply mul_le_mul _ hfa (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hp hK0
      _ = Kerr * Cp * Cg * Xr ^ ((1 : ℝ) / 100000) *
            (((5 * ηc) ^ ((11 : ℝ) / 16)) ^ L * (gc ^ ((3 : ℝ) / 8)) ^ L) := by ring
      _ ≤ Kerr * Cp * Cg * Xr ^ ((1 : ℝ) / 100000) * Xr ^ ((90752 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left hfc (by positivity)
      _ ≤ Kerr * Cp * Cg * Xr ^ (0.90977 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexpo (by positivity)
  -- Theorem 1.1
  have hZ := hC 1 a X le_rfl
  rw [← hXr] at hZ
  -- the threshold
  have hthr : 2 * E / c₁ ≤ Xr ^ ((21 : ℝ) / 100000) := by
    have h1 : Y ^ ((21 : ℝ) / 100000) ≤ Xr ^ ((21 : ℝ) / 100000) :=
      Real.rpow_le_rpow (by positivity) hXY (by norm_num)
    have h2 : Y ^ ((21 : ℝ) / 100000) = 2 * E / c₁ + 1 := by
      rw [hY, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hsplit : Xr ^ (0.90998 : ℝ) = Xr ^ (0.90977 : ℝ) * Xr ^ ((21 : ℝ) / 100000) := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hdeepR : (Tcount (2 * s) A L' : ℝ) - Zcount 1 a X ≤ deepCount (2 * s) a X := by
    exact_mod_cast hdeep
  rw [hjX]
  have hXe0 : 0 ≤ Xr ^ (0.90977 : ℝ) := by positivity
  have hCE : C * Xr ^ (0.90977 : ℝ) ≤ max C 0 * Xr ^ (0.90977 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hXe0
  have hEX : E * Xr ^ (0.90977 : ℝ) ≤ c₁ / 2 * Xr ^ (0.90998 : ℝ) := by
    rw [hsplit]
    have : E ≤ c₁ / 2 * Xr ^ ((21 : ℝ) / 100000) := by
      rw [div_le_iff₀ hc₁0] at hthr; linarith
    nlinarith
  have : E * Xr ^ (0.90977 : ℝ) = Kerr * Cp * Cg * Xr ^ (0.90977 : ℝ) +
      max C 0 * Xr ^ (0.90977 : ℝ) := by rw [hE]; ring
  linarith

end ZeroFreePowers
