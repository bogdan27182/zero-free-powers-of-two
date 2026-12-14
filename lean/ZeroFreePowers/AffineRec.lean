import ZeroFreePowers.CertRho

/-!
# The one-step recursion for the affine sums

`F_(m+1)(v, α, β, t) = ∑_{d₀ ≡ v (2)} ∑_{h₀ ≡ α - β d₀ (5)} K((h₀+t)/10)/10 · F_m(v', α', β, (h₀+t)/10)`,
where `10 v' ≡ v - d₀ (mod 2^(m+1))` and `10 α' ≡ α - β d₀ - h₀ (mod 5^(m+1))` (`Faff_succ`).
It comes from removing the units digit of `a` and of `z`.

Also: `Faff_zero`, and the symmetry `F_m(v, α, β, t) = F_m(C_m - v, α - β C_m, -β, t)` with
`C_m = 10 R_m` (`Faff_symm`), from the digit complement `a ↦ C_m - a` on zero-free words.
-/

namespace ZeroFreePowers

open Finset

lemma Faff_zero (v α β : ℤ) (t : ℝ) : Faff 0 v α β t = 1 := by
  unfold Faff
  rw [show zfw 0 = {0} by decide]
  simp [Int.ModEq, Wt_zero]

/-- `10 x ≡ 10 y (mod 5^(m+1))` exactly when `x ≡ y (mod 5^m)`. -/
lemma ten_mul_modEq_five_iff {m : ℕ} {x y : ℤ} :
    10 * x ≡ 10 * y [ZMOD 5 ^ (m + 1)] ↔ x ≡ y [ZMOD 5 ^ m] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hc : IsCoprime ((5 : ℤ) ^ m) 2 :=
    IsCoprime.pow_left (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  constructor
  · intro h
    have h' : (5 : ℤ) * 5 ^ m ∣ 5 * (2 * (y - x)) := by
      rw [pow_succ] at h
      convert h using 1 <;> ring
    exact hc.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).1 h')
  · intro h
    rw [pow_succ]
    have : (5 : ℤ) ^ m * 5 ∣ (y - x) * 10 := mul_dvd_mul h (by norm_num)
    convert this using 1
    ring

/-- The condition on `a = d₀ + 10 a'`. -/
lemma cond_a_iff {m : ℕ} {v vv : ℤ} {d₀ a' : ℕ} (hvv : (2 : ℤ) ∣ v - d₀ →
    10 * vv ≡ v - d₀ [ZMOD 2 ^ (m + 1)]) :
    ((d₀ + 10 * a' : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (m + 1)] ↔
      ((2 : ℤ) ∣ v - d₀ ∧ (a' : ℤ) ≡ vv [ZMOD 2 ^ m]) := by
  constructor
  · intro h
    have h2 : (2 : ℤ) ∣ v - d₀ := by
      have h1 := (dvd_pow_self 2 (by omega : m + 1 ≠ 0)).trans (Int.ModEq.dvd h)
      push_cast at h1
      omega
    refine ⟨h2, ten_mul_modEq_iff.1 ?_⟩
    refine Int.ModEq.trans ?_ (hvv h2).symm
    have := h.sub_right (d₀ : ℤ)
    push_cast at this
    simpa using this
  · rintro ⟨h2, h⟩
    have h1 : 10 * (a' : ℤ) ≡ 10 * vv [ZMOD 2 ^ (m + 1)] := ten_mul_modEq_iff.2 h
    have := (h1.trans (hvv h2)).add_left (d₀ : ℤ)
    push_cast
    simpa using this

/-- The condition on `z = h₀ + 10 z'`. -/
lemma cond_z_iff {m : ℕ} {α β aa : ℤ} {d₀ h₀ a' z' : ℕ}
    (haa : (5 : ℤ) ∣ α - β * d₀ - h₀ → 10 * aa ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (m + 1)]) :
    ((h₀ + 10 * z' : ℕ) : ℤ) ≡ α - β * ((d₀ + 10 * a' : ℕ) : ℤ) [ZMOD 5 ^ (m + 1)] ↔
      ((5 : ℤ) ∣ α - β * d₀ - h₀ ∧ (z' : ℤ) ≡ aa - β * a' [ZMOD 5 ^ m]) := by
  push_cast
  have key : (h₀ + 10 * (z' : ℤ)) ≡ α - β * (d₀ + 10 * a') [ZMOD 5 ^ (m + 1)] ↔
      10 * ((z' : ℤ) + β * a') ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (m + 1)] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor <;> intro h <;> convert h using 1 <;> ring
  rw [key]
  constructor
  · intro h
    have h5 : (5 : ℤ) ∣ α - β * d₀ - h₀ := by
      have h1 := (dvd_pow_self 5 (by omega : m + 1 ≠ 0)).trans (Int.ModEq.dvd h)
      have h2 : (5 : ℤ) ∣ 10 * ((z' : ℤ) + β * a') := Dvd.dvd.mul_right (by norm_num) _
      have := dvd_add h1 h2
      simpa using this
    refine ⟨h5, ?_⟩
    have := ten_mul_modEq_five_iff.1 (h.trans (haa h5).symm)
    have := this.sub_right (β * a')
    simpa using this
  · rintro ⟨h5, h⟩
    have h1 := ten_mul_modEq_five_iff.2 (h.add_right (β * a'))
    simp only [sub_add_cancel] at h1
    exact h1.trans (haa h5)

/-- **The one-step recursion.** -/
theorem Faff_succ (m : ℕ) (v α β : ℤ) (t : ℝ) (vv : ℕ → ℤ) (aa : ℕ → ℕ → ℤ)
    (hvv : ∀ d₀ : ℕ, (2 : ℤ) ∣ v - d₀ → 10 * vv d₀ ≡ v - d₀ [ZMOD 2 ^ (m + 1)])
    (haa : ∀ d₀ h₀ : ℕ, (5 : ℤ) ∣ α - β * d₀ - h₀ →
      10 * aa d₀ h₀ ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (m + 1)]) :
    Faff (m + 1) v α β t = ∑ d₀ ∈ (Icc 1 9 : Finset ℕ), if (2 : ℤ) ∣ v - d₀ then
      ∑ h₀ ∈ range 10, (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
        Kf ((h₀ + t) / 10) / 10 * Faff m (vv d₀) (aa d₀ h₀) β ((h₀ + t) / 10) else 0) else 0 := by
  conv_lhs => unfold Faff
  rw [Finset.sum_filter, sum_zfw_succ]
  apply Finset.sum_congr rfl
  intro d₀ _
  -- expand the sum over `z`
  have hz : ∀ a' : ℕ, ∑ z ∈ (range (10 ^ (m + 1))).filter
      (fun z : ℕ => (z : ℤ) ≡ α - β * ((d₀ + 10 * a' : ℕ) : ℤ) [ZMOD 5 ^ (m + 1)]), Wt (m + 1) z t =
      ∑ h₀ ∈ range 10, if (5 : ℤ) ∣ α - β * d₀ - h₀ then Kf ((h₀ + t) / 10) / 10 *
        ∑ z' ∈ (range (10 ^ m)).filter (fun z' : ℕ => (z' : ℤ) ≡ aa d₀ h₀ - β * a' [ZMOD 5 ^ m]),
          Wt m z' ((h₀ + t) / 10) else 0 := by
    intro a'
    rw [Finset.sum_filter, show m + 1 = 1 + m by ring, sum_range_ten_pow_add, pow_one]
    apply Finset.sum_congr rfl
    intro h₀ _
    rw [show 1 + m = m + 1 by ring]
    by_cases h5 : (5 : ℤ) ∣ α - β * d₀ - h₀
    · rw [if_pos h5, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z' _
      have hc := cond_z_iff (m := m) (α := α) (β := β) (aa := aa d₀ h₀) (d₀ := d₀) (h₀ := h₀)
        (a' := a') (z' := z') (haa d₀ h₀)
      rw [show (10 : ℕ) * z' = 10 * z' from rfl]
      by_cases hzc : (z' : ℤ) ≡ aa d₀ h₀ - β * a' [ZMOD 5 ^ m]
      · rw [if_pos (hc.2 ⟨h5, hzc⟩), if_pos hzc, show m + 1 = 1 + m by ring,
          show h₀ + 10 * z' = h₀ + 10 ^ 1 * z' by ring, Wt_add, Wt_one, pow_one]
      · rw [if_neg (fun h => hzc (hc.1 h).2), if_neg hzc]
    · rw [if_neg h5]
      apply Finset.sum_eq_zero
      intro z' _
      rw [if_neg]
      intro h
      exact h5 ((cond_z_iff (aa := aa d₀ h₀) (haa d₀ h₀)).1 h).1
  simp_rw [hz]
  by_cases h2 : (2 : ℤ) ∣ v - d₀
  · rw [if_pos h2]
    have ha : ∀ a' : ℕ, ((d₀ + 10 * a' : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (m + 1)] ↔
        (a' : ℤ) ≡ vv d₀ [ZMOD 2 ^ m] := fun a' => by
      rw [cond_a_iff (hvv d₀)]; exact ⟨fun h => h.2, fun h => ⟨h2, h⟩⟩
    rw [Finset.sum_congr rfl (fun a' _ => if_congr (ha a') rfl rfl), ← Finset.sum_filter,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h₀ _
    by_cases h5 : (5 : ℤ) ∣ α - β * d₀ - h₀
    · simp only [if_pos h5]
      rw [← Finset.mul_sum]
      congr 1
    · simp only [if_neg h5, Finset.sum_const_zero]
  · rw [if_neg h2]
    apply Finset.sum_eq_zero
    intro a' _
    rw [if_neg]
    intro h
    exact h2 ((cond_a_iff (hvv d₀)).1 h).1

end ZeroFreePowers
