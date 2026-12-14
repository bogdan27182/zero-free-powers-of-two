import ZeroFreePowers.Sec6Cor67

/-!
# Lemma 6.4: the two results from the literature, and the shift average

The paper proves Lemma 6.4 from two published results that are not in Mathlib. They are stated
here in the form in which the paper uses them.

* `vinoCount r D P`: the number of solutions of the Vinogradov system of degrees `1, …, D` with
  `r` variables on each side in `[1, P]`.
* `FordBound`: Ford's Theorem 3, in the form used in the proof of Lemma 6.4: for each `b > 0`
  there is `C_b` such that with `r = ⌈C_b D²⌉`,
  `N_{r,D}(P) ≤ exp(K_b D³ log(D+2)) P^(2r - D(D+1)/2 + b D²/4)` for all large `D`.
* `KMSBound`: the double-polynomial inequality of Kerr, Mérai and Shparlinski (Lemma 2.5), in
  the form displayed in the proof of Lemma 6.4.

`shift_average`: averaging over the shifts `h ↦ h + xy`, `1 ≤ x, y ≤ P`, costs at most `2P²`.
-/

namespace ZeroFreePowers

open Finset

/-- The number of solutions of the Vinogradov system of degrees `1, …, D` with `r` variables on
each side in `[1, P]`. -/
def vinoCount (r D P : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin r => Icc 1 P) ×ˢ Fintype.piFinset (fun _ : Fin r => Icc 1 P)).filter
    (fun xy => ∀ j ∈ Icc 1 D, ∑ i, xy.1 i ^ j = ∑ i, xy.2 i ^ j)).card

/-- **Ford's Theorem 3**, in the form used in the proof of Lemma 6.4. -/
def FordBound : Prop :=
  ∀ b : ℝ, 0 < b → ∃ Cb Kb : ℝ, 0 < Cb ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ P : ℕ, 1 ≤ P →
    (vinoCount ⌈Cb * D ^ 2⌉₊ D P : ℝ) ≤
      Real.exp (Kb * D ^ 3 * Real.log (D + 2)) *
        (P : ℝ) ^ (2 * (⌈Cb * D ^ 2⌉₊ : ℝ) - D * (D + 1) / 2 + b * D ^ 2 / 4)

/-- **The inequality of Kerr, Mérai and Shparlinski** (their Lemma 2.5), in the form displayed in
the proof of Lemma 6.4: for a polynomial `∑_{t ≤ D} (a_t/q_t) z^t` with reduced coefficients,
`Q = max q_t` and `T = ∑_{x, y ≤ P} e(F(xy))`. -/
def KMSBound : Prop :=
  ∀ P r D : ℕ, 1 ≤ P → 1 ≤ r → 1 ≤ D → ∀ a q : ℕ → ℕ,
    (∀ t ∈ Icc 1 D, 1 ≤ q t ∧ Nat.Coprime (a t) (q t)) →
    (‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        ex (∑ t ∈ Icc 1 D, (a t : ℝ) / q t * ((x * y : ℕ) : ℝ) ^ t)‖ / (P : ℝ) ^ 2) ^ (2 * r ^ 2) ≤
      (64 * r ^ 2 * Real.log (3 * (((Icc 1 D).sup q : ℕ) : ℝ))) ^ ((D : ℝ) / 2) *
        vinoCount r D P * (P : ℝ) ^ (-(2 * r : ℝ) + D * (D + 1) / 2) *
        ∏ t ∈ Icc 1 D,
          min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) + (P : ℝ) ^ (-(t : ℝ)) * (q t : ℝ) ^ (1 / 2 : ℝ))

/-- Shifting a sum of unit complex numbers by `m` changes it by at most `2m`. -/
lemma norm_shift_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (M m : ℕ) :
    ‖∑ h ∈ range M, f (h + m) - ∑ h ∈ range M, f h‖ ≤ 2 * m := by
  have e1 : ∑ h ∈ range M, f (h + m) = ∑ h ∈ Ico m (M + m), f h := by
    rw [Finset.sum_Ico_eq_sum_range, show M + m - m = M by omega]
    apply Finset.sum_congr rfl
    intro h _
    rw [add_comm]
  rw [e1]
  rcases le_or_gt m M with hmM | hmM
  · have e2 : ∑ h ∈ Ico m (M + m), f h = ∑ h ∈ Ico m M, f h + ∑ h ∈ Ico M (M + m), f h :=
      (Finset.sum_Ico_consecutive f hmM (by omega)).symm
    have e3 : ∑ h ∈ range M, f h = ∑ h ∈ range m, f h + ∑ h ∈ Ico m M, f h := by
      simp only [Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive f (Nat.zero_le m) hmM).symm
    rw [e2, e3]
    have h1 : ‖∑ h ∈ Ico M (M + m), f h‖ ≤ m := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ h ∈ Ico M (M + m), ‖f h‖ ≤ ∑ _h ∈ Ico M (M + m), (1 : ℝ) := Finset.sum_le_sum fun h _ => hf h
        _ = m := by simp
    have h2 : ‖∑ h ∈ range m, f h‖ ≤ m := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ h ∈ range m, ‖f h‖ ≤ ∑ _h ∈ range m, (1 : ℝ) := Finset.sum_le_sum fun h _ => hf h
        _ = m := by simp
    calc ‖∑ h ∈ Ico m M, f h + ∑ h ∈ Ico M (M + m), f h - (∑ h ∈ range m, f h + ∑ h ∈ Ico m M, f h)‖
        = ‖∑ h ∈ Ico M (M + m), f h - ∑ h ∈ range m, f h‖ := by congr 1; ring
      _ ≤ ‖∑ h ∈ Ico M (M + m), f h‖ + ‖∑ h ∈ range m, f h‖ := norm_sub_le _ _
      _ ≤ 2 * m := by linarith
  · have h1 : ‖∑ h ∈ Ico m (M + m), f h‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ h ∈ Ico m (M + m), ‖f h‖ ≤ ∑ _h ∈ Ico m (M + m), (1 : ℝ) := Finset.sum_le_sum fun h _ => hf h
        _ = M := by simp
    have h2 : ‖∑ h ∈ range M, f h‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ h ∈ range M, ‖f h‖ ≤ ∑ _h ∈ range M, (1 : ℝ) := Finset.sum_le_sum fun h _ => hf h
        _ = M := by simp
    have hMm : (M : ℝ) ≤ m := by exact_mod_cast hmM.le
    calc ‖∑ h ∈ Ico m (M + m), f h - ∑ h ∈ range M, f h‖
        ≤ ‖∑ h ∈ Ico m (M + m), f h‖ + ‖∑ h ∈ range M, f h‖ := norm_sub_le _ _
      _ ≤ 2 * m := by linarith

/-- **The shift average.** If every double sum `∑_{x,y ≤ P} f(h + xy)` has norm at most `T`,
then `‖∑_{h < M} f h‖ ≤ 2 P² + M T / P²`. -/
lemma shift_average (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (M P : ℕ) (hP : 1 ≤ P) {T : ℝ}
    (hT : ∀ h, ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, f (h + x * y)‖ ≤ T) :
    ‖∑ h ∈ range M, f h‖ ≤ 2 * (P : ℝ) ^ 2 + M * T / (P : ℝ) ^ 2 := by
  have hPr : (0 : ℝ) < (P : ℝ) ^ 2 := by positivity
  have hcard : ((Icc 1 P ×ˢ Icc 1 P).card : ℝ) = (P : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc]
    push_cast
    ring
  -- the average of the shifted sums
  have havg : ∑ h ∈ range M, f h = (1 / (P : ℂ) ^ 2) *
      ∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f h := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((Icc 1 P ×ˢ Icc 1 P).card : ℂ) = (P : ℂ) ^ 2 := by exact_mod_cast hcard
    rw [this]
    have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
    field_simp
  have hshift : ‖∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f (h + xy.1 * xy.2) -
      ∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f h‖ ≤ (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ‖∑ h ∈ range M, f (h + xy.1 * xy.2) - ∑ h ∈ range M, f h‖
        ≤ ∑ _xy ∈ Icc 1 P ×ˢ Icc 1 P, 2 * (P : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro xy hxy
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
          refine (norm_shift_le f hf M _).trans ?_
          have : ((xy.1 * xy.2 : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
            have := Nat.mul_le_mul hxy.1.2 hxy.2.2
            rw [sq]
            exact_mod_cast this
          linarith
      _ = (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hswap : ‖∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f (h + xy.1 * xy.2)‖ ≤ M * T := by
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ range M, ‖∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, f (h + xy.1 * xy.2)‖
        ≤ ∑ _h ∈ range M, T := by
          apply Finset.sum_le_sum
          intro h _
          rw [Finset.sum_product]
          exact hT h
      _ = M * T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [havg, norm_mul]
  have hn : ‖(1 / (P : ℂ) ^ 2)‖ = 1 / (P : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hn]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f h)
    (∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f (h + xy.1 * xy.2)) 0
  rw [sub_zero, sub_zero, norm_sub_rev] at htri
  calc 1 / (P : ℝ) ^ 2 * ‖∑ xy ∈ Icc 1 P ×ˢ Icc 1 P, ∑ h ∈ range M, f h‖
      ≤ 1 / (P : ℝ) ^ 2 * ((P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) + M * T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (P : ℝ) ^ 2 + M * T / (P : ℝ) ^ 2 := by field_simp

end ZeroFreePowers
