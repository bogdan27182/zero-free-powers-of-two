import ZeroFreePowers.Lem64Poly

/-!
# Lemma 6.4, part C: the double sum as a polynomial phase with reduced coefficients

`double_sum_poly`: `∑_{x,y ≤ P} e(u (1 + w)^(xy) / 5^γ)` has the same norm as
`∑_{x,y ≤ P} e(∑_{1 ≤ t < D} (a_t/q_t) (xy)^t)`, where `a_t/q_t` is `b_t/5^γ` in lowest terms.
`qt_eq`: when the valuation of `b_t` is `v < γ`, the reduced denominator is `5^(γ - v)`.
-/

namespace ZeroFreePowers

open Finset

/-- The reduced denominator of `b / 5^γ`. -/
def qden (γ : ℕ) (b : ZMod (5 ^ γ)) : ℕ := 5 ^ γ / Nat.gcd b.val (5 ^ γ)

/-- The reduced numerator of `b / 5^γ`. -/
def qnum (γ : ℕ) (b : ZMod (5 ^ γ)) : ℕ := b.val / Nat.gcd b.val (5 ^ γ)

lemma qden_pos (γ : ℕ) (b : ZMod (5 ^ γ)) : 1 ≤ qden γ b := by
  unfold qden
  apply Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _))
  exact Nat.gcd_pos_of_pos_right _ (by positivity)

lemma qden_le (γ : ℕ) (b : ZMod (5 ^ γ)) : qden γ b ≤ 5 ^ γ := Nat.div_le_self _ _

lemma qnum_coprime (γ : ℕ) (b : ZMod (5 ^ γ)) : Nat.Coprime (qnum γ b) (qden γ b) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by positivity))

lemma qnum_div_qden (γ : ℕ) (b : ZMod (5 ^ γ)) :
    (qnum γ b : ℝ) / qden γ b = (b.val : ℝ) / 5 ^ γ := by
  unfold qnum qden
  have hg : 0 < Nat.gcd b.val (5 ^ γ) := Nat.gcd_pos_of_pos_right _ (by positivity)
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hg.ne'),
    Nat.cast_div (Nat.gcd_dvd_right _ _) (by exact_mod_cast hg.ne')]
  push_cast
  have hg' : (Nat.gcd b.val (5 ^ γ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp

/-- **The reduced denominator in the window.** -/
lemma qden_eq {γ v a : ℕ} {b : ZMod (5 ^ γ)} (hv : v < γ) (ha : Nat.Coprime a 5)
    (hb : b.val = 5 ^ v * a) : qden γ b = 5 ^ (γ - v) := by
  unfold qden
  have e : 5 ^ γ = 5 ^ v * 5 ^ (γ - v) := by rw [← pow_add]; congr 1; omega
  rw [hb, e, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (ha.pow_right _), mul_one,
    Nat.mul_div_cancel_left _ (by positivity)]

lemma ex_mod {a b n : ℕ} (hn : 0 < n) (h : a % n = b % n) : ex ((a : ℝ) / n) = ex ((b : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.1 (show a ≡ b [MOD n] from h))
  have hm' : (b : ℝ) - a = n * m := by exact_mod_cast hm
  have e : (a : ℝ) / n = (b : ℝ) / n + ((-m : ℤ) : ℝ) := by
    push_cast
    field_simp
    linarith
  rw [e, ex_add_intCast]

/-- **The double sum as a polynomial phase.** -/
lemma double_sum_poly {k w' u γ D P : ℕ} (hk : 1 ≤ k) (hD : γ ≤ k * D) (hD1 : 1 ≤ D) :
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, ex (((u * (1 + 5 ^ k * w') ^ (x * y) : ℕ) : ℝ) / 5 ^ γ)‖ =
      ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, ex (∑ t ∈ Icc 1 (D - 1),
        (qnum γ (bt k w' u γ D t) : ℝ) / qden γ (bt k w' u γ D t) * ((x * y : ℕ) : ℝ) ^ t)‖ := by
  set b := bt k w' u γ D with hbdef
  have hpt : ∀ z : ℕ, ex (((u * (1 + 5 ^ k * w') ^ z : ℕ) : ℝ) / 5 ^ γ) =
      ex ((b 0).val / 5 ^ γ) * ex (∑ t ∈ Icc 1 (D - 1),
        (qnum γ (b t) : ℝ) / qden γ (b t) * (z : ℝ) ^ t) := by
    intro z
    have hcong : (u * (1 + 5 ^ k * w') ^ z) % 5 ^ γ =
        (∑ t ∈ range D, (b t).val * z ^ t) % 5 ^ γ := by
      rw [← ZMod.natCast_eq_natCast_iff', poly_mod hk hD z]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      rfl
    have h1 : ex (((u * (1 + 5 ^ k * w') ^ z : ℕ) : ℝ) / 5 ^ γ) =
        ex (((∑ t ∈ range D, (b t).val * z ^ t : ℕ) : ℝ) / 5 ^ γ) := by
      have := ex_mod (n := 5 ^ γ) (by positivity) hcong
      push_cast at this ⊢
      exact this
    rw [h1, ← ex_add]
    push_cast
    congr 1
    rw [Finset.sum_div]
    have hsplit : range D = {0} ∪ Icc 1 (D - 1) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_union (by simp)]
    rw [Finset.sum_singleton, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [qnum_div_qden]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [norm_mul, norm_ex, one_mul]

end ZeroFreePowers
