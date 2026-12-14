import ZeroFreePowers.Affine

/-!
# The Fourier expansion on the period (Section 2.2)

For `j ≥ 1` let `P = P_j`. The residues `r < P` with `2^(r+P) mod 10^j ∈ 𝒮_j` form `phiSet j`.
For `A ≥ j` and `L ≥ 0`, `Tcount j A L` counts the `i < L` with `2^(A+i) mod 10^j ∈ 𝒮_j`
(the paper's `T_j(I')` for `I' = [A, A+L)`).

* `Tcount_le`: `T ≤ L |phiSet|/P + (2/P) ∑_{k=1}^{P/2} |G_k| |Φ_k|`, where
  `G_k = ∑_{i<L} e(k(A+i)/P)` and `Φ_k = ∑_{r ∈ phiSet} e(k(P-r)/P)`.
* `norm_Gsum_le`: `|G_k| ≤ min(L, P/(2k))` for `1 ≤ k ≤ P/2`.
* `norm_Phi_eq`: `|Φ_k| = |∑_{x ∈ 𝒮_j} e(k · dlog x / P)|`.
* `card_phiSet`: `|phiSet j| = E_j`.
-/

namespace ZeroFreePowers

open Finset

lemma ex_neg (x : ℝ) : ex (-x) = starRingEnd ℂ (ex x) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma le_period (j : ℕ) : j ≤ period j := by
  unfold period
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have : j - 1 < 5 ^ (j - 1) := Nat.lt_pow_self (by norm_num)
  omega

/-- The residues modulo `P_j` with a zero-free ending. -/
def phiSet (j : ℕ) : Finset ℕ :=
  (range (period j)).filter (fun r => 2 ^ (r + period j) % 10 ^ j ∈ Sw j)

/-- The count `T_j([A, A+L))`. -/
def Tcount (j A L : ℕ) : ℕ := ((range L).filter (fun i => 2 ^ (A + i) % 10 ^ j ∈ Sw j)).card

lemma two_pow_mod_eq_period {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    2 ^ n % 10 ^ j = 2 ^ (n % period j + period j) % 10 ^ j := by
  rw [two_pow_mod_eq_iff hj hn (by have := le_period j; omega)]
  unfold Nat.ModEq
  rw [Nat.add_mod_right, Nat.mod_mod]

/-- The bijection between `phiSet j` and `𝒮_j`. -/
lemma two_pow_dlog_mod {j x : ℕ} (hj : 1 ≤ j) (hx : x ∈ Sw j) :
    2 ^ (dlog j x + period j) % 10 ^ j = x := by
  have hx' := mem_Sw.1 hx
  have h5 : ¬ 5 ∣ x := not_five_dvd_of_mem_Sw hj hx
  have hmod : 2 ^ (dlog j x + period j) ≡ x [MOD 10 ^ j] := by
    rw [show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; norm_num,
      ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow j j (by norm_num))]
    constructor
    · have e1 : 2 ^ (dlog j x + period j) ≡ 0 [MOD 2 ^ j] :=
        Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (by have := le_period j; omega))
      exact e1.trans (Nat.modEq_zero_iff_dvd.2 hx'.2).symm
    · rw [pow_add]
      have hP : 2 ^ period j ≡ 1 [MOD 5 ^ j] := (two_pow_modEq_one_iff hj).2 dvd_rfl
      calc 2 ^ dlog j x * 2 ^ period j ≡ x * 1 [MOD 5 ^ j] := (dlog_spec hj h5).mul hP
        _ = x := mul_one x
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt hx'.1.1]

lemma dlog_two_pow_mod {j r : ℕ} (hj : 1 ≤ j) (hr : r < period j) :
    dlog j (2 ^ (r + period j) % 10 ^ j) = r := by
  have h1 : 2 ^ r ≡ 2 ^ (r + period j) % 10 ^ j [MOD 5 ^ j] := by
    have e1 : 2 ^ (r + period j) % 10 ^ j ≡ 2 ^ (r + period j) [MOD 5 ^ j] := by
      rw [show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; norm_num]
      exact (Nat.mod_modEq _ _).of_mul_left _
    have hP : 2 ^ period j ≡ 1 [MOD 5 ^ j] := (two_pow_modEq_one_iff hj).2 dvd_rfl
    refine Nat.ModEq.trans ?_ e1.symm
    rw [pow_add]
    calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
      _ ≡ 2 ^ r * 2 ^ period j [MOD 5 ^ j] := hP.symm.mul_left _
  have h2 := dlog_modEq hj h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt (dlog_lt _ _), Nat.mod_eq_of_lt hr] at h2

lemma sum_phiSet_eq {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : 1 ≤ j) (f : ℕ → M) :
    ∑ r ∈ phiSet j, f r = ∑ x ∈ Sw j, f (dlog j x) := by
  apply Finset.sum_nbij' (fun r => 2 ^ (r + period j) % 10 ^ j) (fun x => dlog j x)
  · intro r hr
    exact (Finset.mem_filter.1 hr).2
  · intro x hx
    simp only [phiSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨dlog_lt _ _, by rw [two_pow_dlog_mod hj hx]; exact hx⟩
  · intro r hr
    exact dlog_two_pow_mod hj (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)
  · intro x hx
    exact two_pow_dlog_mod hj hx
  · intro r hr
    rw [dlog_two_pow_mod hj (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]

lemma card_phiSet {j : ℕ} (hj : 1 ≤ j) : (phiSet j).card = fib j 0 := by
  rw [← card_Sw, Finset.card_eq_sum_ones, sum_phiSet_eq hj, ← Finset.card_eq_sum_ones]

/-- `Φ_k`. -/
noncomputable def Phi (j k : ℕ) : ℂ :=
  ∑ r ∈ phiSet j, ex ((k * (period j - r) : ℕ) / period j)

/-- `G_k`. -/
noncomputable def Gsum (P A L k : ℕ) : ℂ := ∑ i ∈ range L, ex ((k * (A + i) : ℕ) / P)

lemma ex_mul_sub_div {k P r : ℕ} (hP : 0 < P) (hr : r ≤ P) :
    ex ((k * (P - r) : ℕ) / P) = starRingEnd ℂ (ex ((k * r : ℕ) / P)) := by
  rw [← ex_neg]
  have : ((k * (P - r) : ℕ) : ℝ) / P = -(((k * r : ℕ) : ℝ) / P) + ((k : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hr]
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    push_cast
    field_simp
    ring
  rw [this, ex_add_intCast]

/-- `|Φ_k| = |∑_{x ∈ 𝒮_j} e(k dlog x / P)|`. -/
lemma norm_Phi_eq {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ‖Phi j k‖ = ‖∑ x ∈ Sw j, ex ((k * dlog j x : ℕ) / period j)‖ := by
  unfold Phi
  rw [← sum_phiSet_eq hj (fun r => ex ((k * r : ℕ) / period j))]
  have : ∑ r ∈ phiSet j, ex ((k * (period j - r) : ℕ) / period j) =
      starRingEnd ℂ (∑ r ∈ phiSet j, ex ((k * r : ℕ) / period j)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    exact ex_mul_sub_div (period_pos j)
      (Finset.mem_range.1 (Finset.mem_filter.1 hr).1).le
  rw [this, Complex.norm_conj]

/-! ### The expansion -/

lemma indicator_eq {P n r : ℕ} (hP : 0 < P) (hr : r < P) :
    (if n % P = r then (1 : ℂ) else 0) =
      (1 / P : ℂ) * ∑ k ∈ range P, ex ((k * (n + (P - r)) : ℕ) / P) := by
  rw [sum_ex_orth hP]
  have hiff : P ∣ n + (P - r) ↔ n % P = r := by
    constructor
    · intro h
      have h1 : n + (P - r) ≡ r + (P - r) [MOD P] := by
        rw [show r + (P - r) = P by omega]
        exact (Nat.modEq_zero_iff_dvd.2 h).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
      have h2 := Nat.ModEq.add_right_cancel' _ h1
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt hr] at h2
    · intro h
      have : n = P * (n / P) + r := by rw [← h]; exact (Nat.div_add_mod n P).symm
      rw [this, show P * (n / P) + r + (P - r) = P * (n / P + 1) by
        rw [Nat.mul_add, mul_one]; omega]
      exact dvd_mul_right _ _
  by_cases h : n % P = r
  · rw [if_pos h, if_pos (hiff.2 h)]
    have : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]

/-- **The Fourier expansion.** -/
theorem Tcount_eq {j A L : ℕ} (hj : 1 ≤ j) (hA : j ≤ A) :
    (Tcount j A L : ℂ) =
      (1 / period j : ℂ) * ∑ k ∈ range (period j), Gsum (period j) A L k * Phi j k := by
  set P := period j with hP
  have hP0 : 0 < P := period_pos j
  -- the count as a double sum of indicators
  have h1 : (Tcount j A L : ℂ) = ∑ i ∈ range L, ∑ r ∈ phiSet j,
      (if (A + i) % P = r then (1 : ℂ) else 0) := by
    unfold Tcount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    have hmem : 2 ^ (A + i) % 10 ^ j ∈ Sw j ↔ (A + i) % P ∈ phiSet j := by
      rw [two_pow_mod_eq_period hj (by omega)]
      simp only [phiSet, Finset.mem_filter, Finset.mem_range, hP]
      exact ⟨fun h => ⟨Nat.mod_lt _ hP0, h⟩, fun h => h.2⟩
    by_cases h : 2 ^ (A + i) % 10 ^ j ∈ Sw j
    · rw [if_pos h, if_pos (hmem.1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hmem.2 h'))]
  rw [h1]
  have h2 : ∀ i r, r ∈ phiSet j → (if (A + i) % P = r then (1 : ℂ) else 0) =
      (1 / P : ℂ) * ∑ k ∈ range P, ex ((k * (A + i) : ℕ) / P) * ex ((k * (P - r) : ℕ) / P) := by
    intro i r hr
    rw [indicator_eq hP0 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← ex_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r hr => h2 i r hr))]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold Gsum Phi
  rw [Finset.sum_mul_sum]

/-! ### The kernel bound -/

lemma ex_sub_mul_div {k P n : ℕ} (hP : 0 < P) (hk : k ≤ P) :
    ex (((P - k) * n : ℕ) / P) = starRingEnd ℂ (ex ((k * n : ℕ) / P)) := by
  rw [mul_comm (P - k) n, mul_comm k n]
  exact ex_mul_sub_div hP hk

lemma norm_Gsum_sym {P A L k : ℕ} (hP : 0 < P) (hk : k ≤ P) :
    ‖Gsum P A L (P - k)‖ = ‖Gsum P A L k‖ := by
  unfold Gsum
  rw [show ∑ i ∈ range L, ex (((P - k) * (A + i) : ℕ) / P) =
      starRingEnd ℂ (∑ i ∈ range L, ex ((k * (A + i) : ℕ) / P)) by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ex_sub_mul_div hP hk,
    Complex.norm_conj]

lemma norm_Phi_sym {j k : ℕ} (hk : k ≤ period j) : ‖Phi j (period j - k)‖ = ‖Phi j k‖ := by
  unfold Phi
  rw [show ∑ r ∈ phiSet j, ex (((period j - k) * (period j - r) : ℕ) / period j) =
      starRingEnd ℂ (∑ r ∈ phiSet j, ex ((k * (period j - r) : ℕ) / period j)) by
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ => ex_sub_mul_div (period_pos j) hk,
    Complex.norm_conj]

lemma norm_Gsum_le_L (P A L k : ℕ) : ‖Gsum P A L k‖ ≤ L := by
  unfold Gsum
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex]

/-- `|∑_{i<L} e(k(A+i)/P)| ≤ P/(2k)` for `1 ≤ k ≤ P/2`. -/
lemma norm_Gsum_le {P A L k : ℕ} (hk : 1 ≤ k) (hkP : 2 * k ≤ P) :
    ‖Gsum P A L k‖ ≤ P / (2 * k) := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set ζ := ex ((k : ℝ) / P) with hζ
  have hterm : ∀ i, ex ((k * (A + i) : ℕ) / P) = ex ((k * A : ℕ) / P) * ζ ^ i := by
    intro i
    rw [hζ, ← ex_natCast_mul, ← ex_add]
    congr 1
    push_cast
    ring
  unfold Gsum
  simp_rw [hterm, ← Finset.mul_sum]
  rw [norm_mul, norm_ex, one_mul]
  -- `|ζ - 1| = 2 sin(πk/P) ≥ 4k/P`
  have hnorm : ‖ζ - 1‖ = 2 * Real.sin (Real.pi * k / P) := by
    rw [hζ]
    unfold ex
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / P : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.pi * (k / P) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have hx : 0 ≤ Real.sin (Real.pi * k / P) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ hP]
      have : (k : ℝ) ≤ P := by exact_mod_cast (show k ≤ P by omega)
      nlinarith [Real.pi_pos]
    rw [show 2 * Real.pi * (k / P) / 2 = Real.pi * k / P by ring, abs_mul, abs_two,
      abs_of_nonneg hx]
  have hsin : 4 * k / P ≤ 2 * Real.sin (Real.pi * k / P) := by
    have hle : Real.pi * k / P ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hP]
      have : (2 * k : ℝ) ≤ P := by exact_mod_cast hkP
      nlinarith [Real.pi_pos]
    have := Real.mul_le_sin (by positivity) hle
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : 2 / Real.pi * (Real.pi * k / P) = 2 * k / P := by field_simp
    rw [h2] at this
    have h4 : 4 * (k : ℝ) / P = 2 * (2 * k / P) := by ring
    linarith
  have hpos : 0 < ‖ζ - 1‖ := by
    rw [hnorm]
    have : 0 < 4 * (k : ℝ) / P := by positivity
    linarith
  have hne : ζ ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖ζ ^ L - 1‖ ≤ 2 := by
    calc ‖ζ ^ L - 1‖ ≤ ‖ζ ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hζ, norm_ex]; norm_num
  calc ‖ζ ^ L - 1‖ / ‖ζ - 1‖ ≤ 2 / ‖ζ - 1‖ := div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ 2 / (4 * k / P) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [hnorm]; exact hsin
    _ = P / (2 * k) := by field_simp; ring

/-! ### The bound for `T_j` -/

lemma sum_erase_zero_le {P : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hsym : ∀ k, k ≤ P → f (P - k) = f k) :
    ∑ k ∈ (range P).erase 0, f k ≤ 2 * ∑ k ∈ Icc 1 (P / 2), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not ((range P).erase 0) (fun k => k ≤ P / 2)]
  have h1 : ∑ k ∈ ((range P).erase 0).filter (fun k => k ≤ P / 2), f k ≤
      ∑ k ∈ Icc 1 (P / 2), f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
      rw [Finset.mem_Icc]; omega
    · intro k _ _; exact hf k
  have h2 : ∑ k ∈ ((range P).erase 0).filter (fun k => ¬ k ≤ P / 2), f k ≤
      ∑ k ∈ Icc 1 (P / 2), f k := by
    set B := ((range P).erase 0).filter (fun k => ¬ k ≤ P / 2) with hB
    have hinj : Set.InjOn (fun k => P - k) ↑B := by
      intro k hk k' hk' h
      simp only [hB, Finset.coe_filter, Finset.mem_erase, Finset.mem_range,
        Set.mem_ofPred_eq] at hk hk'
      simp only at h
      omega
    calc ∑ k ∈ B, f k = ∑ k ∈ B, f (P - k) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [hB, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
            exact (hsym k (by omega)).symm
      _ = ∑ k ∈ B.image (fun k => P - k), f k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Icc 1 (P / 2), f k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k' hk'
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hk'
            simp only [hB, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
            rw [Finset.mem_Icc]; omega
          · intro k _ _; exact hf k
  linarith

/-- **The Fourier bound for `T_j`.** -/
theorem Tcount_le {j A L : ℕ} (hj : 1 ≤ j) (hA : j ≤ A) :
    (Tcount j A L : ℝ) ≤ L * fib j 0 / period j +
      2 / period j * ∑ k ∈ Icc 1 (period j / 2), ‖Gsum (period j) A L k‖ * ‖Phi j k‖ := by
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
  have hzle : z.re ≤ (1 / P) * ∑ k ∈ (range P).erase 0, ‖Gsum P A L k‖ * ‖Phi j k‖ := by
    refine (Complex.re_le_norm z).trans ?_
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

end ZeroFreePowers
