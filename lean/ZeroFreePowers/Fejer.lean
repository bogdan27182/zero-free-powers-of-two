import ZeroFreePowers.Fourier

/-!
# Exponential sums: geometric sums and a Fejér-kernel existence lemma

`dZ x` is the distance from `x` to the nearest integer. A geometric sum of `e(βt)` is at most
`1/(2 dZ β)` (`norm_geom_ex_le`). If all Weyl sums `∑_t e(m x_t)`, `1 ≤ m < R`, are at most `E`
with `R E < T/2` and `R ≥ 2/ℓ²`, then some `x_t` lies within `ℓ/2` of a prescribed point modulo
one (`exists_near_of_weyl`). The proof expands the nonnegative Fejér kernel `|∑_{j<R} e(jz)|²`.
-/

namespace ZeroFreePowers

open Finset
open scoped Real

/-- The distance to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

lemma dZ_nonneg (x : ℝ) : 0 ≤ dZ x := abs_nonneg _

lemma dZ_le_half (x : ℝ) : dZ x ≤ 1 / 2 := abs_sub_round x

lemma dZ_le (x : ℝ) (n : ℤ) : dZ x ≤ |x - n| := round_le x n

lemma dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  apply le_antisymm
  · calc dZ (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ x := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf
  · calc dZ x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ (-x) := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf

lemma abs_sin_sub_int_mul_pi (y : ℝ) (n : ℤ) : |Real.sin (y - n * π)| = |Real.sin y| := by
  rw [Real.sin_sub, Real.sin_int_mul_pi, mul_zero, sub_zero, abs_mul]
  have h := Real.sin_sq_add_cos_sq ((n : ℝ) * π)
  rw [Real.sin_int_mul_pi] at h
  have h1 : |Real.cos (n * π)| = 1 := by
    have h2 : |Real.cos (n * π)| ^ 2 = 1 := by rw [sq_abs]; linarith
    have h3 := abs_nonneg (Real.cos (n * π))
    nlinarith
  rw [h1, mul_one]

lemma two_dZ_le_abs_sin (x : ℝ) : 2 * dZ x ≤ |Real.sin (π * x)| := by
  set n := round x
  set w := x - n with hw
  have hw2 : |w| ≤ 1 / 2 := abs_sub_round x
  have e : π * x = π * w + n * π := by rw [hw]; ring
  rw [e, show π * w + n * π = (π * w + 2 * (n * π)) - n * π by ring]
  have h1 : |Real.sin (π * w + 2 * (n * π) - n * π)| = |Real.sin (π * w)| := by
    rw [abs_sin_sub_int_mul_pi]
    rw [show π * w + 2 * ((n : ℝ) * π) = π * w + ((2 * n : ℤ) : ℝ) * π by push_cast; ring]
    rw [show π * w + ((2 * n : ℤ) : ℝ) * π = π * w - ((-(2 * n) : ℤ) : ℝ) * π by push_cast; ring,
      abs_sin_sub_int_mul_pi]
  rw [h1]
  have hsym : |Real.sin (π * w)| = Real.sin (π * |w|) := by
    rcases le_total 0 w with h | h
    · have hw' := le_abs_self w
      rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    · have hw' := neg_le_abs w
      rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_of_nonpos]
      have : 0 ≤ Real.sin (π * -w) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at this
      linarith
  rw [hsym]
  have := Real.mul_le_sin (x := π * |w|) (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg w])
  have hπ : 0 < π := Real.pi_pos
  have hdz : dZ x = |w| := rfl
  calc 2 * dZ x = 2 / π * (π * |w|) := by rw [hdz]; field_simp
    _ ≤ Real.sin (π * |w|) := this

lemma norm_ex_sub_one (x : ℝ) : ‖ex x - 1‖ = 2 * |Real.sin (π * x)| := by
  have e : ex x - 1 = ((Real.cos (2 * π * x) - 1 : ℝ) : ℂ) + (Real.sin (2 * π * x) : ℂ) *
      Complex.I := by
    unfold ex
    rw [show 2 * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [e, Complex.norm_add_mul_I, show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul,
    Real.sin_two_mul]
  have hc := Real.sin_sq_add_cos_sq (π * x)
  have key : (2 * Real.cos (π * x) ^ 2 - 1 - 1) ^ 2 +
      (2 * Real.sin (π * x) * Real.cos (π * x)) ^ 2 = (2 * |Real.sin (π * x)|) ^ 2 := by
    rw [mul_pow 2 |Real.sin (π * x)| 2, sq_abs]
    linear_combination (4 * Real.cos (π * x) ^ 2 - 4) * hc
  rw [key]
  exact Real.sqrt_sq (by positivity)

/-- `‖∑_{t<T} e(βt + γ)‖ ≤ 1/(2 dZ β)`. -/
lemma norm_geom_ex_le (β γ : ℝ) (T : ℕ) (hβ : 0 < dZ β) :
    ‖∑ t ∈ range T, ex (β * t + γ)‖ ≤ 1 / (2 * dZ β) := by
  have hsum : ∑ t ∈ range T, ex (β * t + γ) = ex γ * ∑ t ∈ range T, ex β ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ex_add, mul_comm β, ex_natCast_mul, mul_comm]
  have hne : ex β ≠ 1 := by
    intro h
    have h0 := norm_ex_sub_one β
    rw [h, sub_self, norm_zero] at h0
    have := two_dZ_le_abs_sin β
    linarith
  have hgeom : (∑ t ∈ range T, ex β ^ t) * (ex β - 1) = ex β ^ T - 1 := geom_sum_mul _ _
  have hden : 4 * dZ β ≤ ‖ex β - 1‖ := by
    rw [norm_ex_sub_one]
    linarith [two_dZ_le_abs_sin β]
  have hnum : ‖ex β ^ T - 1‖ ≤ 2 := by
    calc ‖ex β ^ T - 1‖ ≤ ‖ex β ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ex, one_pow, norm_one]; norm_num
  rw [hsum, norm_mul, norm_ex, one_mul]
  have hpos : 0 < ‖ex β - 1‖ := by linarith
  have h1 : ‖∑ t ∈ range T, ex β ^ t‖ * ‖ex β - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hnum
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (∑ t ∈ range T, ex β ^ t),
    mul_le_mul_of_nonneg_left hden (norm_nonneg (∑ t ∈ range T, ex β ^ t))]

/-! ### The Fejér existence lemma -/

lemma ex_mul_sub (a b z : ℝ) : ex (a * z) * starRingEnd ℂ (ex (b * z)) = ex ((a - b) * z) := by
  rw [← ex_neg, ← ex_add]
  ring_nf

/-- **Existence from Weyl sums.** If `R ≥ 2/ℓ²`, `ℓ ≤ 1`, every Weyl sum `∑_t e(m x_t)`,
`1 ≤ m < R`, has norm at most `E`, and `R E < T/2`, then some `x_t` lies within `ℓ/2` of `c`
modulo one. -/
theorem exists_near_of_weyl {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (R : ℕ) (hR : 2 / ℓ ^ 2 ≤ R) (E : ℝ)
    (hE : ∀ m : ℕ, 1 ≤ m → m < R → ‖∑ t ∈ s, ex (m * x t)‖ ≤ E)
    (hRE : R * E < s.card / 2) :
    ∃ t ∈ s, dZ (x t - c) < ℓ / 2 := by
  by_contra hno
  push Not at hno
  have hR2 : (2 : ℝ) ≤ R := le_trans (by rw [le_div_iff₀ (by positivity)]; nlinarith) hR
  have hR2' : 2 ≤ R := by exact_mod_cast hR2
  have hE0 : 0 ≤ E := le_trans (norm_nonneg _) (hE 1 le_rfl (by omega))
  -- the Dirichlet kernel `D(z) = ∑_{j<R} e(jz)`
  set D : ℝ → ℂ := fun z => ∑ j ∈ range R, ex (j * z) with hD
  -- far points have small kernel
  have hfar : ∀ t ∈ s, ‖D (x t - c)‖ ^ 2 ≤ 1 / ℓ ^ 2 := by
    intro t ht
    have hd := hno t ht
    have hpos : 0 < dZ (x t - c) := by linarith
    have h1 : ‖D (x t - c)‖ ≤ 1 / (2 * dZ (x t - c)) := by
      have := norm_geom_ex_le (x t - c) 0 R hpos
      simpa [hD, mul_comm] using this
    have h2 : 1 / (2 * dZ (x t - c)) ≤ 1 / ℓ := by
      rw [div_le_div_iff₀ (by positivity) hℓ]
      linarith
    have h3 : ‖D (x t - c)‖ ≤ 1 / ℓ := h1.trans h2
    calc ‖D (x t - c)‖ ^ 2 ≤ (1 / ℓ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = 1 / ℓ ^ 2 := by ring
  have hupper : ∑ t ∈ s, ‖D (x t - c)‖ ^ 2 ≤ s.card / ℓ ^ 2 := by
    calc ∑ t ∈ s, ‖D (x t - c)‖ ^ 2 ≤ ∑ t ∈ s, 1 / ℓ ^ 2 := Finset.sum_le_sum hfar
      _ = s.card / ℓ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- expanding the kernel
  set S : ℝ → ℂ := fun y => ∑ t ∈ s, ex (y * x t) with hS
  have hexp : ((∑ t ∈ s, ‖D (x t - c)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range R, ∑ k ∈ range R, ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k) := by
    push_cast
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [← Complex.ofReal_pow, hsq, hD, map_sum, Finset.sum_mul, Finset.mul_sum, ex_mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ex_add]
    ring_nf
  have hS0 : S 0 = s.card := by simp [hS, ex_zero]
  have hSm : ∀ j k : ℕ, j ∈ range R → k ∈ range R → j ≠ k → ‖S ((j : ℝ) - k)‖ ≤ E := by
    intro j k hj hk hjk
    rw [Finset.mem_range] at hj hk
    rcases lt_or_gt_of_ne hjk with h | h
    · have e : S ((j : ℝ) - k) = starRingEnd ℂ (S ((k - j : ℕ) : ℝ)) := by
        rw [hS, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← ex_neg]
        congr 1
        push_cast [Nat.cast_sub h.le]
        ring
      rw [e, Complex.norm_conj]
      exact hE (k - j) (by omega) (by omega)
    · have e : S ((j : ℝ) - k) = S ((j - k : ℕ) : ℝ) := by
        congr 1
        push_cast [Nat.cast_sub h.le]
        ring
      rw [e]
      exact hE (j - k) (by omega) (by omega)
  -- the diagonal gives `R T`, the rest at most `R² E`
  have hsplit : ∑ j ∈ range R, ∑ k ∈ range R, ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k) =
      R * s.card + ∑ j ∈ range R, ∑ k ∈ (range R).erase j,
        ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k) := by
    rw [show (R : ℂ) * s.card = ∑ j ∈ range R, (s.card : ℂ) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.add_sum_erase _ _ hj, sub_self, zero_mul, neg_zero, ex_zero, one_mul, hS0]
  have hoff : ‖∑ j ∈ range R, ∑ k ∈ (range R).erase j,
      ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k)‖ ≤ R * R * E := by
    calc _ ≤ ∑ j ∈ range R, ‖∑ k ∈ (range R).erase j,
          ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range R, ∑ k ∈ (range R).erase j, E := by
          refine Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul, norm_ex, one_mul]
          exact hSm j k hj (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
      _ ≤ ∑ j ∈ range R, (R : ℝ) * E := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by
            exact_mod_cast (Finset.card_erase_le).trans (by simp)) hE0
      _ = R * R * E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hlower : (R : ℝ) * s.card - R * R * E ≤ ∑ t ∈ s, ‖D (x t - c)‖ ^ 2 := by
    have h := congrArg Complex.re (hexp.trans hsplit)
    rw [Complex.ofReal_re, Complex.add_re] at h
    rw [h]
    have h1 : ((R : ℂ) * s.card).re = R * s.card := by simp
    rw [h1]
    have h2 := Complex.re_le_norm (∑ j ∈ range R, ∑ k ∈ (range R).erase j,
      ex (-(((j : ℝ) - k) * c)) * S ((j : ℝ) - k))
    have h3 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hoff)
    linarith
  -- combine: `R T - R² E ≤ T/ℓ² ≤ R T/2`
  have hT : (s.card : ℝ) / ℓ ^ 2 ≤ R * s.card / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ R * ℓ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hR
    nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
  have hRpos : (0 : ℝ) < R := by linarith
  have : (R : ℝ) * (s.card / 2) ≤ R * (R * E) := by nlinarith
  have := le_of_mul_le_mul_left this hRpos
  linarith

end ZeroFreePowers
