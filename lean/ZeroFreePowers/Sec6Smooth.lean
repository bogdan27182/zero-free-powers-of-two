import ZeroFreePowers.Sec6Cor69

/-!
# Section 6: smoothing an interval of residues with the discrete Fejér kernel

For `Q ≥ 1` and `1 ≤ H ≤ Q`, `fejK Q H d = |∑_{j<H} e(jd/Q)|² / H` is a nonnegative kernel with
mean one on `ℤ/Q` (`sum_fejK`). The smoothed indicator of `[a, b) ⊆ [0, Q)`,
`smooth Q H a b x = (1/Q) ∑_{z ∈ [a,b)} fejK Q H (x - z)`, lies in `[0, 1]`, is a trigonometric
polynomial with frequencies `j - j'`, `j, j' < H` (`smooth_eq`), whose coefficients have total
size at most `3 + 2 log H` (`sum_norm_coef_le`), and differs from the indicator by at most
`8Q/(HD)` at every point at distance at least `D` from `0`, `Q`, `a` and `b` (`smooth_err`).
-/

namespace ZeroFreePowers

open Finset

/-- `e(n/Q)` depends only on `n mod Q`, for integers `n`. -/
lemma ex_int_div_mod {Q : ℕ} (hQ : 0 < Q) (n : ℤ) :
    ex ((n : ℝ) / Q) = ex (((n % Q : ℤ) : ℝ) / Q) := by
  have h := Int.emod_add_mul_ediv n Q
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (n : ℝ) / Q = ((n % Q : ℤ) : ℝ) / Q + ((n / Q : ℤ) : ℝ) := by
    have h' : (n : ℝ) = ((n % Q : ℤ) : ℝ) + (Q : ℝ) * ((n / Q : ℤ) : ℝ) := by exact_mod_cast h.symm
    rw [h']
    field_simp
  rw [e, ex_add_intCast]

lemma ex_neg_int (x : ℝ) : ex (-x) = starRingEnd ℂ (ex x) := ex_neg x

/-- Orthogonality over `ℤ/Q` for integer frequencies. -/
lemma sum_ex_int_orth {Q : ℕ} (hQ : 0 < Q) (τ : ℤ) :
    ∑ z ∈ range Q, ex ((τ * z : ℤ) / Q) = if (Q : ℤ) ∣ τ then (Q : ℂ) else 0 := by
  set τ' := (τ % Q).toNat with hτ'
  have hτ0 : 0 ≤ τ % Q := Int.emod_nonneg _ (by exact_mod_cast hQ.ne')
  have hτc : ((τ' : ℕ) : ℤ) = τ % Q := Int.toNat_of_nonneg hτ0
  have hterm : ∀ z : ℕ, ex ((τ * z : ℤ) / Q) = ex ((z * τ' : ℕ) / Q) := by
    intro z
    have e1 : ((z * τ' : ℕ) : ℝ) = (((z * τ' : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [e1, ex_int_div_mod hQ (τ * z), ex_int_div_mod hQ ((z * τ' : ℕ) : ℤ)]
    congr 3
    push_cast
    rw [hτc]
    have h := (Int.mod_modEq τ Q).mul_right (z : ℤ)
    rw [mul_comm (z : ℤ)]
    exact h.symm
  simp_rw [hterm]
  rw [sum_ex_orth hQ]
  have : (Q ∣ τ') ↔ (Q : ℤ) ∣ τ := by
    rw [← Int.natCast_dvd_natCast, hτc, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
      Int.emod_emod_of_dvd _ (dvd_refl _)]
  simp only [this]

/-- The discrete Fejér kernel. -/
noncomputable def fejK (Q H : ℕ) (d : ℤ) : ℝ := ‖∑ j ∈ range H, ex ((j * d : ℤ) / Q)‖ ^ 2 / H

lemma fejK_nonneg (Q H : ℕ) (d : ℤ) : 0 ≤ fejK Q H d := by unfold fejK; positivity

/-- The kernel as a double sum. -/
lemma fejK_eq (Q H : ℕ) (d : ℤ) : (fejK Q H d : ℂ) =
    (1 / H : ℂ) * ∑ j ∈ range H, ∑ j' ∈ range H, ex ((((j : ℤ) - j') * d : ℤ) / Q) := by
  unfold fejK
  rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro j' _
  rw [← ex_neg, ← ex_add]
  congr 1
  push_cast
  ring

/-- **The kernel has mean one.** -/
lemma sum_fejK {Q H : ℕ} (hH : 1 ≤ H) (hHQ : H ≤ Q) (x : ℤ) :
    ∑ z ∈ range Q, fejK Q H (x - z) = Q := by
  have hQ : 0 < Q := by omega
  have key : (∑ z ∈ range Q, fejK Q H (x - z) : ℂ) = Q := by
    simp_rw [fejK_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ j ∈ range H, ∑ z ∈ range Q, ∑ j' ∈ range H,
        ex ((((j : ℤ) - j') * (x - z) : ℤ) / Q) =
        ∑ j' ∈ range H, ex ((((j : ℤ) - j') * x : ℤ) / Q) *
          (if (Q : ℤ) ∣ -((j : ℤ) - j') then (Q : ℂ) else 0) := by
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j' _
      rw [← sum_ex_int_orth hQ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← ex_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner]
    have hdiag : ∀ j ∈ range H, ∑ j' ∈ range H, ex ((((j : ℤ) - j') * x : ℤ) / Q) *
        (if (Q : ℤ) ∣ -((j : ℤ) - j') then (Q : ℂ) else 0) = Q := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.sum_eq_single j]
      · simp [ex_zero]
      · intro j' hj' hne
        rw [Finset.mem_range] at hj'
        rw [if_neg, mul_zero]
        rintro ⟨k, hk⟩
        have h1 : ((j : ℤ) - j') = -(Q * k) := by linarith
        rcases lt_trichotomy k 0 with h | h | h
        · have : (Q : ℤ) ≤ (j : ℤ) - j' := by rw [h1]; nlinarith
          omega
        · subst h; simp at h1; omega
        · have : (j : ℤ) - j' ≤ -(Q : ℤ) := by rw [h1]; nlinarith
          omega
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    field_simp
  exact_mod_cast key

/-- The smoothed indicator of `[a, b)`. -/
noncomputable def smooth (Q H a b x : ℕ) : ℝ := (1 / Q) * ∑ z ∈ Ico a b, fejK Q H ((x : ℤ) - z)

lemma smooth_nonneg (Q H a b x : ℕ) : 0 ≤ smooth Q H a b x := by
  unfold smooth
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => fejK_nonneg _ _ _)

lemma smooth_le_one {Q H a b : ℕ} (hH : 1 ≤ H) (hHQ : H ≤ Q) (hb : b ≤ Q) (x : ℕ) :
    smooth Q H a b x ≤ 1 := by
  unfold smooth
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h1 : ∑ z ∈ Ico a b, fejK Q H ((x : ℤ) - z) ≤ ∑ z ∈ range Q, fejK Q H ((x : ℤ) - z) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Finset.mem_Ico] at hz
      simp only [Finset.mem_range]
      omega
    · intro z _ _; exact fejK_nonneg _ _ _
  rw [sum_fejK hH hHQ] at h1
  rw [one_div, inv_mul_le_iff₀ hQ, mul_one]
  exact h1

/-- The Fourier coefficients of the smoothed indicator. -/
noncomputable def coef (Q H a b j j' : ℕ) : ℂ :=
  (1 / ((Q : ℂ) * H)) * ∑ z ∈ Ico a b, ex ((-(((j : ℤ) - j') * z) : ℤ) / Q)

/-- **The smoothed indicator is a trigonometric polynomial.** -/
lemma smooth_eq (Q H a b x : ℕ) : (smooth Q H a b x : ℂ) =
    ∑ j ∈ range H, ∑ j' ∈ range H, coef Q H a b j j' * ex ((((j : ℤ) - j') * x : ℤ) / Q) := by
  have hsum : (smooth Q H a b x : ℂ) = ∑ z ∈ Ico a b, ∑ j ∈ range H, ∑ j' ∈ range H,
      (1 / ((Q : ℂ) * H)) * ex ((((j : ℤ) - j') * ((x : ℤ) - z) : ℤ) / Q) := by
    unfold smooth
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [fejK_eq, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j' _
    rw [← mul_assoc]
    congr 1
    push_cast
    ring
  rw [hsum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  unfold coef
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hex : ex ((((j : ℤ) - j') * ((x : ℤ) - z) : ℤ) / Q) =
      ex ((-(((j : ℤ) - j') * z) : ℤ) / Q) * ex ((((j : ℤ) - j') * x : ℤ) / Q) := by
    rw [← ex_add]; congr 1; push_cast; ring
  rw [hex]
  ring

/-! ### The size of the coefficients -/

lemma norm_sum_Ico_ex_le {Q a ℓ : ℕ} (hQ : 0 < Q) {τ : ℤ} (hτ0 : τ ≠ 0) (hτQ : 2 * |τ| ≤ Q) :
    ‖∑ z ∈ Ico a (a + ℓ), ex ((-(τ * z) : ℤ) / Q)‖ ≤ (Q : ℝ) / |(τ : ℝ)| := by
  have hτpos : (0 : ℝ) < |(τ : ℝ)| := by exact_mod_cast abs_pos.2 hτ0
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift : ∀ i : ℕ, ex ((-(τ * ((a + i : ℕ) : ℤ)) : ℤ) / Q) =
      ex ((-(τ * a) : ℤ) / Q) * ex ((-(τ * i) : ℤ) / Q) := by
    intro i; rw [← ex_add]; congr 1; push_cast; ring
  simp_rw [hshift, ← Finset.mul_sum]
  rw [norm_mul, norm_ex, one_mul]
  set u := ((-τ) % (Q : ℤ)).toNat with hu
  have hu0 : 0 ≤ (-τ) % (Q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hQ.ne')
  have huc : ((u : ℕ) : ℤ) = (-τ) % Q := Int.toNat_of_nonneg hu0
  have hterm : ∀ i : ℕ, ex ((-(τ * i) : ℤ) / Q) = ex ((u * i : ℕ) / Q) := by
    intro i
    have e1 : ((u * i : ℕ) : ℝ) = (((u * i : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [e1, ex_int_div_mod hQ, ex_int_div_mod hQ ((u * i : ℕ) : ℤ)]
    congr 3
    push_cast
    rw [huc]
    have h := (Int.mod_modEq (-τ) Q).mul_right (i : ℤ)
    rw [show -(τ * (i : ℤ)) = -τ * i by ring]
    exact h.symm
  simp_rw [hterm]
  have hQz : ¬ (Q : ℤ) ∣ τ := by
    rintro ⟨k, hk⟩
    have : (Q : ℤ) ≤ |τ| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ Q)]
      have : 1 ≤ |k| := Int.one_le_abs (by rintro rfl; simp at hk; exact hτ0 hk)
      nlinarith
    omega
  have hum : ¬ Q ∣ u := by
    intro h
    apply hQz
    have : (Q : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.2 h
    rw [huc] at this
    have h2 := Int.dvd_of_emod_eq_zero (Int.emod_emod_of_dvd (-τ) (dvd_refl (Q : ℤ)) ▸
      Int.emod_eq_zero_of_dvd this)
    exact (dvd_neg.1 h2)
  have hb := norm_geom_le (L := ℓ) hQ hum
  have huQ : u < Q := by
    have := Int.emod_lt_of_pos (-τ) (show (0 : ℤ) < Q by exact_mod_cast hQ)
    omega
  rw [Nat.mod_eq_of_lt huQ] at hb
  refine hb.trans ?_
  -- both terms are at most `Q/(2|τ|)`
  have hu1 : 0 < u := Nat.pos_of_ne_zero (fun h => hum (h ▸ dvd_zero Q))
  have hcases : ((u : ℝ) = |(τ : ℝ)| ∧ ((Q - u : ℕ) : ℝ) ≥ |(τ : ℝ)|) ∨
      (((Q - u : ℕ) : ℝ) = |(τ : ℝ)| ∧ (u : ℝ) ≥ |(τ : ℝ)|) := by
    rcases lt_or_gt_of_ne hτ0 with hneg | hpos
    · left
      have : (-τ) % (Q : ℤ) = -τ := Int.emod_eq_of_lt (by omega) (by
        have : |τ| = -τ := abs_of_neg hneg
        omega)
      rw [this] at huc
      have habs : |τ| = -τ := abs_of_neg hneg
      constructor
      · have : (u : ℤ) = |τ| := by rw [huc, habs]
        exact_mod_cast this
      · have : ((Q - u : ℕ) : ℤ) ≥ |τ| := by push_cast [huQ.le]; omega
        exact_mod_cast this
    · right
      have : (-τ) % (Q : ℤ) = Q - τ := by
        rw [show -τ = (Q - τ) + (-1) * Q by ring, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by have : |τ| = τ := abs_of_pos hpos; omega)
          (by omega)
      rw [this] at huc
      have habs : |τ| = τ := abs_of_pos hpos
      constructor
      · have : ((Q - u : ℕ) : ℤ) = |τ| := by push_cast [huQ.le]; omega
        exact_mod_cast this
      · have : (u : ℤ) ≥ |τ| := by omega
        exact_mod_cast this
  have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    have : (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) ≤ Q / (2 * |(τ : ℝ)|) :=
      div_le_div_of_nonneg_left hQr (by positivity) (by linarith)
    have e : (Q : ℝ) / (2 * |(τ : ℝ)|) + Q / (2 * |(τ : ℝ)|) = Q / |(τ : ℝ)| := by
      field_simp; ring
    linarith
  · rw [h1]
    have : (Q : ℝ) / (2 * (u : ℝ)) ≤ Q / (2 * |(τ : ℝ)|) :=
      div_le_div_of_nonneg_left hQr (by positivity) (by linarith)
    have e : (Q : ℝ) / (2 * |(τ : ℝ)|) + Q / (2 * |(τ : ℝ)|) = Q / |(τ : ℝ)| := by
      field_simp; ring
    linarith

/-- Every coefficient is at most `2 / (H (|j - j'| + 1))`. -/
lemma norm_coef_le {Q H a b j j' : ℕ} (hH : 1 ≤ H) (h2H : 2 * H ≤ Q) (hab : a ≤ b) (hb : b ≤ Q)
    (hj : j < H) (hj' : j' < H) :
    ‖coef Q H a b j j'‖ ≤ 2 / (H * (|(j : ℝ) - j'| + 1)) := by
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  unfold coef
  rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rcases eq_or_ne j j' with rfl | hne
  · have hsum : ‖∑ z ∈ Ico a b, ex ((-(((j : ℤ) - j) * z) : ℤ) / Q)‖ ≤ (b - a : ℕ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_ex]
    have hba : ((b - a : ℕ) : ℝ) ≤ Q := by exact_mod_cast (show b - a ≤ Q by omega)
    rw [show (2 : ℝ) / (H * (|(j : ℝ) - j| + 1)) = 2 / H by simp]
    calc 1 / ((Q : ℝ) * H) * ‖∑ z ∈ Ico a b, ex ((-(((j : ℤ) - j) * z) : ℤ) / Q)‖
        ≤ 1 / ((Q : ℝ) * H) * Q := mul_le_mul_of_nonneg_left (hsum.trans hba) (by positivity)
      _ = 1 / H := by field_simp
      _ ≤ 2 / H := by gcongr; norm_num
  · set τ : ℤ := (j : ℤ) - j' with hτ
    have hτ0 : τ ≠ 0 := by omega
    have hτQ : 2 * |τ| ≤ Q := by
      have : |τ| < H := by rw [abs_lt]; omega
      omega
    have hsum := norm_sum_Ico_ex_le (a := a) (ℓ := b - a) hQ hτ0 hτQ
    rw [Nat.add_sub_cancel' hab] at hsum
    have hτr : (|(τ : ℝ)|) = |(j : ℝ) - j'| := by rw [hτ]; push_cast; rfl
    have hτpos : (0 : ℝ) < |(τ : ℝ)| := by exact_mod_cast abs_pos.2 hτ0
    have hτ1 : (1 : ℝ) ≤ |(τ : ℝ)| := by exact_mod_cast Int.one_le_abs hτ0
    calc 1 / ((Q : ℝ) * H) * ‖∑ z ∈ Ico a b, ex ((-(((j : ℤ) - j') * z) : ℤ) / Q)‖
        ≤ 1 / ((Q : ℝ) * H) * (Q / |(τ : ℝ)|) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / (H * |(τ : ℝ)|) := by field_simp
      _ ≤ 2 / (H * (|(j : ℝ) - j'| + 1)) := by
          rw [← hτr, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

lemma sum_inv_dist_le {H j : ℕ} (hj : j < H) :
    ∑ j' ∈ range H, 1 / (|(j : ℝ) - j'| + 1) ≤ 2 * (1 + Real.log H) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun j' => 1 / (|(j : ℝ) - j'| + 1))
    (show j + 1 ≤ H by omega)
  rw [← hsplit]
  have hharm : ∀ n : ℕ, n ≤ H → ∑ t ∈ range n, (1 : ℝ) / (t + 1) ≤ 1 + Real.log H := by
    intro n hn
    have h1 : ∑ t ∈ range n, (1 : ℝ) / (t + 1) = (harmonic n : ℝ) := by
      rw [harmonic]; push_cast
      exact Finset.sum_congr rfl fun t _ => by rw [one_div]
    rw [h1]
    refine (harmonic_le_one_add_log n).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; exact Real.log_natCast_nonneg H
    · have := Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn : (n : ℝ) ≤ H)
      linarith
  have h1 : ∑ j' ∈ range (j + 1), 1 / (|(j : ℝ) - j'| + 1) ≤ 1 + Real.log H := by
    rw [← Finset.sum_range_reflect]
    have e : ∀ t ∈ range (j + 1), 1 / (|(j : ℝ) - ((j + 1 - 1 - t : ℕ) : ℝ)| + 1) =
        1 / ((t : ℝ) + 1) := by
      intro t ht
      rw [Finset.mem_range] at ht
      congr 2
      rw [show j + 1 - 1 - t = j - t by omega, Nat.cast_sub (by omega)]
      rw [show (j : ℝ) - (j - t) = t by ring, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl e]
    exact hharm (j + 1) (by omega)
  have h2 : ∑ j' ∈ Ico (j + 1) H, 1 / (|(j : ℝ) - j'| + 1) ≤ 1 + Real.log H := by
    rw [Finset.sum_Ico_eq_sum_range]
    have e : ∀ t ∈ range (H - (j + 1)), 1 / (|(j : ℝ) - ((j + 1 + t : ℕ) : ℝ)| + 1) ≤
        1 / ((t : ℝ) + 1) := by
      intro t _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      rw [show (j : ℝ) - (j + 1 + t) = -(t + 1) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    exact (Finset.sum_le_sum e).trans (hharm _ (by omega))
  linarith

/-- **The coefficients have total size `O(log H)`.** -/
lemma sum_norm_coef_le {Q H a b : ℕ} (hH : 1 ≤ H) (h2H : 2 * H ≤ Q) (hab : a ≤ b) (hb : b ≤ Q) :
    ∑ j ∈ range H, ∑ j' ∈ range H, ‖coef Q H a b j j'‖ ≤ 4 * (1 + Real.log H) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  calc ∑ j ∈ range H, ∑ j' ∈ range H, ‖coef Q H a b j j'‖
      ≤ ∑ j ∈ range H, ∑ j' ∈ range H, 2 / (H * (|(j : ℝ) - j'| + 1)) := by
        apply Finset.sum_le_sum; intro j hj
        apply Finset.sum_le_sum; intro j' hj'
        exact norm_coef_le hH h2H hab hb (Finset.mem_range.1 hj) (Finset.mem_range.1 hj')
    _ = ∑ j ∈ range H, (2 / H) * ∑ j' ∈ range H, 1 / (|(j : ℝ) - j'| + 1) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j' _
        field_simp
    _ ≤ ∑ _j ∈ range H, (2 / H) * (2 * (1 + Real.log H)) := by
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left (sum_inv_dist_le (Finset.mem_range.1 hj)) (by positivity)
    _ = 4 * (1 + Real.log H) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring

/-! ### The error away from the endpoints -/

/-- The circular distance on `ℤ/Q` between residues `x, z < Q`. -/
def cdist (Q x z : ℕ) : ℕ := if x ≤ z then min (z - x) (Q + x - z) else min (x - z) (Q + z - x)

lemma cdist_le {Q x z : ℕ} (hx : x < Q) (hz : z < Q) : cdist Q x z ≤ Q := by
  unfold cdist; split_ifs <;> omega

lemma norm_geom_cdist {Q H x z : ℕ} (hx : x < Q) (hz : z < Q) (hxz : x ≠ z) :
    ‖∑ j ∈ range H, ex ((j * ((x : ℤ) - z) : ℤ) / Q)‖ ≤ (Q : ℝ) / cdist Q x z := by
  have hQ : 0 < Q := by omega
  set u := if z ≤ x then x - z else x + Q - z with hu
  have huQ : u < Q := by rw [hu]; split_ifs <;> omega
  have hu0 : 0 < u := by rw [hu]; split_ifs <;> omega
  have hterm : ∀ j : ℕ, ex ((j * ((x : ℤ) - z) : ℤ) / Q) = ex ((u * j : ℕ) / Q) := by
    intro j
    have e1 : ((u * j : ℕ) : ℝ) = (((u * j : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [e1, ex_int_div_mod hQ, ex_int_div_mod hQ ((u * j : ℕ) : ℤ)]
    congr 3
    push_cast
    have hmod : ((x : ℤ) - z) ≡ (u : ℤ) [ZMOD Q] := by
      rw [hu]
      split_ifs with h
      · push_cast [h]; rfl
      · rw [Int.modEq_iff_dvd]
        exact ⟨1, by push_cast [show z ≤ x + Q by omega]; ring⟩
    have := hmod.mul_left (j : ℤ)
    rw [mul_comm (u : ℤ)]
    exact this
  simp_rw [hterm]
  have hum : ¬ Q ∣ u := fun h => by
    have := Nat.le_of_dvd hu0 h
    omega
  have hb := norm_geom_le (L := H) hQ hum
  rw [Nat.mod_eq_of_lt huQ] at hb
  refine hb.trans ?_
  have hcd : cdist Q x z = min u (Q - u) := by
    unfold cdist
    rw [hu]
    split_ifs <;> omega
  have hc1 : (1 : ℝ) ≤ cdist Q x z := by
    rw [hcd]; exact_mod_cast (show 1 ≤ min u (Q - u) by omega)
  have hcu : (cdist Q x z : ℝ) ≤ u := by
    rw [hcd]; exact_mod_cast min_le_left _ _
  have hcQu : (cdist Q x z : ℝ) ≤ ((Q - u : ℕ) : ℝ) := by
    rw [hcd]; exact_mod_cast min_le_right _ _
  have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h1 : (Q : ℝ) / (2 * (u : ℝ)) ≤ Q / (2 * cdist Q x z) :=
    div_le_div_of_nonneg_left hQr (by positivity) (by linarith)
  have h2 : (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) ≤ Q / (2 * cdist Q x z) :=
    div_le_div_of_nonneg_left hQr (by positivity) (by linarith)
  have e : (Q : ℝ) / (2 * cdist Q x z) + Q / (2 * cdist Q x z) = Q / cdist Q x z := by
    field_simp; ring
  linarith

lemma fejK_le_cdist {Q H x z : ℕ} (hH : 1 ≤ H) (hx : x < Q) (hz : z < Q) (hxz : x ≠ z) :
    fejK Q H ((x : ℤ) - z) ≤ (Q : ℝ) ^ 2 / (H * (cdist Q x z : ℝ) ^ 2) := by
  unfold fejK
  have h := norm_geom_cdist (H := H) hx hz hxz
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hc : (0 : ℝ) < cdist Q x z := by
    have : 1 ≤ cdist Q x z := by unfold cdist; split_ifs <;> omega
    exact_mod_cast this
  calc ‖∑ j ∈ range H, ex ((j * ((x : ℤ) - z) : ℤ) / Q)‖ ^ 2 / H
      ≤ ((Q : ℝ) / cdist Q x z) ^ 2 / H := by
        apply div_le_div_of_nonneg_right _ hHr.le
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (Q : ℝ) ^ 2 / (H * (cdist Q x z : ℝ) ^ 2) := by field_simp

/-- The tail of `1/cdist²`. -/
lemma tail_cdist {Q x D : ℕ} (hD : 1 ≤ D) (hx : x < Q) :
    ∑ z ∈ (range Q).filter (fun z => D ≤ cdist Q x z), (1 : ℝ) / (cdist Q x z : ℝ) ^ 2 ≤ 8 / D := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := (range Q).filter (fun z => D ≤ cdist Q x z))
    (t := Icc D Q) (g := fun z => cdist Q x z) (f := fun t => (1 : ℝ) / (t : ℝ) ^ 2) (by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_range] at hz
      exact Finset.mem_Icc.2 ⟨hz.2, cdist_le hx hz.1⟩)]
  have hfib : ∀ t ∈ Icc D Q, (((range Q).filter (fun z => D ≤ cdist Q x z)).filter
      (fun z => cdist Q x z = t)).card ≤ 4 := by
    intro t _
    calc (((range Q).filter (fun z => D ≤ cdist Q x z)).filter (fun z => cdist Q x z = t)).card
        ≤ ({x + t, x + t - Q, Q + x - t, x - t} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_range] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton]
          obtain ⟨⟨hzQ, _⟩, hzt⟩ := hz
          unfold cdist at hzt
          split_ifs at hzt <;> omega
      _ ≤ 4 := Finset.card_le_four
  calc ∑ t ∈ Icc D Q, ∑ _z ∈ ((range Q).filter (fun z => D ≤ cdist Q x z)).filter
        (fun z => cdist Q x z = t), (1 : ℝ) / (t : ℝ) ^ 2
      ≤ ∑ t ∈ Icc D Q, 4 * ((1 : ℝ) / (t : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib t ht) (by positivity)
    _ = 4 * ∑ t ∈ Icc D Q, ((t : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; simp [one_div]
    _ ≤ 4 * ∑ t ∈ Ioo (D - 1) (Q + 1), ((t : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [Finset.mem_Icc] at ht
          simp only [Finset.mem_Ioo]
          omega
        · intro t _ _; positivity
    _ ≤ 4 * (2 / ((D - 1 : ℕ) + 1)) := by
        apply mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by norm_num)
    _ = 8 / D := by
        rw [show ((D - 1 : ℕ) : ℝ) + 1 = D by rw [Nat.cast_sub hD]; push_cast; ring]
        ring

/-- The points at distance at least `D` from `0`, `Q`, `a` and `b`. -/
def Safe (Q D a b x : ℕ) : Prop :=
  D ≤ x ∧ x + D ≤ Q ∧ (x + D ≤ a ∨ a + D ≤ x) ∧ (x + D ≤ b ∨ b + D ≤ x)

instance (Q D a b x : ℕ) : Decidable (Safe Q D a b x) := by unfold Safe; infer_instance

lemma same_side {Q D a b x z : ℕ} (hs : Safe Q D a b x) (hz : z < Q) (hd : cdist Q x z < D) :
    (z ∈ Ico a b ↔ x ∈ Ico a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold cdist at hd
  simp only [Finset.mem_Ico]
  split_ifs at hd <;> omega

/-- **The smoothing error at a safe point.** -/
lemma smooth_err {Q H a b D x : ℕ} (hH : 1 ≤ H) (hHQ : H ≤ Q) (hb : b ≤ Q) (hD : 1 ≤ D)
    (hx : x < Q) (hs : Safe Q D a b x) :
    |(if x ∈ Ico a b then (1 : ℝ) else 0) - smooth Q H a b x| ≤ 8 * Q / (H * D) := by
  classical
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  set φ : ℕ → ℝ := fun z => if z ∈ Ico a b then 1 else 0 with hφ
  have hsm : smooth Q H a b x = (1 / Q) * ∑ z ∈ range Q, φ z * fejK Q H ((x : ℤ) - z) := by
    unfold smooth
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (range Q) (fun z => z ∈ Ico a b)]
    have h1 : (range Q).filter (fun z => z ∈ Ico a b) = Ico a b := by
      ext z; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h1]
    have h2 : ∑ z ∈ (range Q).filter (fun z => ¬ z ∈ Ico a b), φ z * fejK Q H ((x : ℤ) - z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      simp only [Finset.mem_filter] at hz
      show (if z ∈ Ico a b then (1 : ℝ) else 0) * _ = 0
      rw [if_neg hz.2, zero_mul]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro z hz
    show _ = (if z ∈ Ico a b then (1 : ℝ) else 0) * _
    rw [if_pos hz, one_mul]
  have hone : φ x = (1 / Q) * ∑ z ∈ range Q, φ x * fejK Q H ((x : ℤ) - z) := by
    rw [← Finset.mul_sum, sum_fejK hH hHQ]
    field_simp
  change |φ x - smooth Q H a b x| ≤ _
  rw [hsm, hone, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ z ∈ range Q, |φ x * fejK Q H ((x : ℤ) - z) - φ z * fejK Q H ((x : ℤ) - z)| ≤
      if D ≤ cdist Q x z then (Q : ℝ) ^ 2 / (H * (cdist Q x z : ℝ) ^ 2) else 0 := by
    intro z hz
    rw [Finset.mem_range] at hz
    rw [← sub_mul, abs_mul, abs_of_nonneg (fejK_nonneg _ _ _)]
    split_ifs with hcd
    · have hφd : |φ x - φ z| ≤ 1 := by
        simp only [hφ]; split_ifs <;> norm_num
      have hxz : x ≠ z := by
        rintro rfl; unfold cdist at hcd; simp at hcd; omega
      calc |φ x - φ z| * fejK Q H ((x : ℤ) - z) ≤ 1 * fejK Q H ((x : ℤ) - z) :=
            mul_le_mul_of_nonneg_right hφd (fejK_nonneg _ _ _)
        _ ≤ (Q : ℝ) ^ 2 / (H * (cdist Q x z : ℝ) ^ 2) := by
            rw [one_mul]; exact fejK_le_cdist hH hx hz hxz
    · push Not at hcd
      have := same_side hs hz hcd
      have hφeq : φ x = φ z := by
        show (if x ∈ Ico a b then (1 : ℝ) else 0) = if z ∈ Ico a b then 1 else 0
        simp only [this]
      rw [hφeq, sub_self, abs_zero, zero_mul]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Q)]
  calc 1 / (Q : ℝ) * |∑ z ∈ range Q, (φ x * fejK Q H ((x : ℤ) - z) - φ z * fejK Q H ((x : ℤ) - z))|
      ≤ 1 / (Q : ℝ) * ∑ z ∈ range Q, (if D ≤ cdist Q x z then
          (Q : ℝ) ^ 2 / (H * (cdist Q x z : ℝ) ^ 2) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 1 / (Q : ℝ) * ((Q : ℝ) ^ 2 / H * ∑ z ∈ (range Q).filter (fun z => D ≤ cdist Q x z),
          (1 : ℝ) / (cdist Q x z : ℝ) ^ 2) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        field_simp
    _ ≤ 1 / (Q : ℝ) * ((Q : ℝ) ^ 2 / H * (8 / D)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (tail_cdist hD hx) (by positivity)
    _ = 8 * Q / (H * D) := by field_simp

/-- The unsafe points lie in four intervals of length at most `2D`. -/
lemma not_safe_mem {Q D a b x : ℕ} (hx : x < Q) (hab : a ≤ b) (hb : b ≤ Q) (hns : ¬ Safe Q D a b x) :
    x ∈ Ico 0 (min D Q) ∨ x ∈ Ico (Q - D) Q ∨ x ∈ Ico (a - D) (min (a + D) Q) ∨
      x ∈ Ico (b - D) (min (b + D) Q) := by
  unfold Safe at hns
  simp only [Finset.mem_Ico]
  omega

end ZeroFreePowers
