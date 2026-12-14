import ZeroFreePowers.MainTheorem

/-!
# Rigorous bounds for the kernel `K`

* `Kf_eq_kf`: `K(x) = |f(x)|` with `f(x) = 1 + 2 ∑_{d=1}^4 cos 2πdx`.
* `Kf_eq_poly`: `K(x) = |P(cos 2πx)|` with `P(y) = 16y⁴ + 8y³ - 12y² - 4y + 1`.
* `abs_kf_chord`: for `u = (1-λ)a + λb` with `0 ≤ λ ≤ 1`,
  `|f(u)| ≤ (1-λ)|f(a)| + λ|f(b)| + 2369 (b-a)²/8`, from `|f''| ≤ 240π² < 2369`.
* `cos_taylor`: `|cos t - ∑_{k<8} (-1)^k t^(2k)/(2k)!| ≤ 2|t|^16/16!` for `|t| ≤ 8`.
-/

namespace ZeroFreePowers

open Real

/-- `f(x) = 1 + 2 ∑_{d=1}^4 cos 2πdx`. -/
noncomputable def kf (x : ℝ) : ℝ :=
  1 + 2 * (Real.cos (2 * π * x) + Real.cos (2 * π * (2 * x)) + Real.cos (2 * π * (3 * x)) +
    Real.cos (2 * π * (4 * x)))

lemma Kf_eq_kf (x : ℝ) : Kf x = |kf x| := Kf_eq x

/-- `P(y) = 16y⁴ + 8y³ - 12y² - 4y + 1`. -/
def Ppoly (y : ℝ) : ℝ := 16 * y ^ 4 + 8 * y ^ 3 - 12 * y ^ 2 - 4 * y + 1

lemma kf_eq_poly (x : ℝ) : kf x = Ppoly (Real.cos (2 * π * x)) := by
  unfold kf Ppoly
  set θ := 2 * π * x with hθ
  have h2 : Real.cos (2 * π * (2 * x)) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show 2 * π * (2 * x) = 2 * θ by rw [hθ]; ring, Real.cos_two_mul]
  have h3 : Real.cos (2 * π * (3 * x)) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show 2 * π * (3 * x) = 3 * θ by rw [hθ]; ring, Real.cos_three_mul]
  have h4 : Real.cos (2 * π * (4 * x)) = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
    rw [show 2 * π * (4 * x) = 2 * (2 * θ) by rw [hθ]; ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h2, h3, h4]
  ring

lemma Kf_eq_poly (x : ℝ) : Kf x = |Ppoly (Real.cos (2 * π * x))| := by
  rw [Kf_eq_kf, kf_eq_poly]

/-! ### Derivatives of `f` -/

/-- `f'`. -/
noncomputable def kf1 (x : ℝ) : ℝ :=
  -2 * (2 * π * Real.sin (2 * π * x) + 2 * π * 2 * Real.sin (2 * π * (2 * x)) +
    2 * π * 3 * Real.sin (2 * π * (3 * x)) + 2 * π * 4 * Real.sin (2 * π * (4 * x)))

/-- `f''`. -/
noncomputable def kf2 (x : ℝ) : ℝ :=
  -2 * ((2 * π) ^ 2 * Real.cos (2 * π * x) + (2 * π * 2) ^ 2 * Real.cos (2 * π * (2 * x)) +
    (2 * π * 3) ^ 2 * Real.cos (2 * π * (3 * x)) + (2 * π * 4) ^ 2 * Real.cos (2 * π * (4 * x)))

lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun x => Real.cos (2 * π * (k * x))) (-(2 * π * k) * Real.sin (2 * π * (k * x))) x := by
  have h := (((hasDerivAt_id x).const_mul k).const_mul (2 * π)).cos
  simp only [id_eq, mul_one] at h
  exact h.congr_deriv (by ring)

lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun x => Real.sin (2 * π * (k * x))) ((2 * π * k) * Real.cos (2 * π * (k * x))) x := by
  have h := (((hasDerivAt_id x).const_mul k).const_mul (2 * π)).sin
  simp only [id_eq, mul_one] at h
  exact h.congr_deriv (by ring)

lemma hasDerivAt_kf (x : ℝ) : HasDerivAt kf (kf1 x) x := by
  have h1 := hasDerivAt_cos_mul 1 x
  have h2 := hasDerivAt_cos_mul 2 x
  have h3 := hasDerivAt_cos_mul 3 x
  have h4 := hasDerivAt_cos_mul 4 x
  simp only [one_mul] at h1
  have := ((((h1.fun_add h2).fun_add h3).fun_add h4).const_mul 2).const_add 1
  exact this.congr_deriv (by unfold kf1; ring)

lemma hasDerivAt_kf1 (x : ℝ) : HasDerivAt kf1 (kf2 x) x := by
  have h1 := hasDerivAt_sin_mul 1 x
  have h2 := hasDerivAt_sin_mul 2 x
  have h3 := hasDerivAt_sin_mul 3 x
  have h4 := hasDerivAt_sin_mul 4 x
  simp only [one_mul] at h1
  have := (((((h1.const_mul (2 * π)).fun_add (h2.const_mul (2 * π * 2))).fun_add
    (h3.const_mul (2 * π * 3))).fun_add (h4.const_mul (2 * π * 4))).const_mul (-2))
  exact this.congr_deriv (by unfold kf2; ring)

lemma abs_kf2_le (x : ℝ) : |kf2 x| ≤ 2369 := by
  unfold kf2
  have hc : ∀ y, |Real.cos y| ≤ 1 := Real.abs_cos_le_one
  have hπ : π < 3.1416 := Real.pi_lt_d4
  have hπ0 : 0 < π := Real.pi_pos
  have key : |(2 * π) ^ 2 * Real.cos (2 * π * x) + (2 * π * 2) ^ 2 * Real.cos (2 * π * (2 * x)) +
      (2 * π * 3) ^ 2 * Real.cos (2 * π * (3 * x)) + (2 * π * 4) ^ 2 * Real.cos (2 * π * (4 * x))| ≤
      120 * π ^ 2 := by
    have e : ∀ c y : ℝ, 0 ≤ c → |c * Real.cos y| ≤ c := fun c y hc0 => by
      rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_right hc0 (hc y)
    calc _ ≤ |(2 * π) ^ 2 * Real.cos (2 * π * x)| + |(2 * π * 2) ^ 2 * Real.cos (2 * π * (2 * x))| +
          |(2 * π * 3) ^ 2 * Real.cos (2 * π * (3 * x))| +
          |(2 * π * 4) ^ 2 * Real.cos (2 * π * (4 * x))| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ (2 * π) ^ 2 + (2 * π * 2) ^ 2 + (2 * π * 3) ^ 2 + (2 * π * 4) ^ 2 := by
          gcongr <;> exact e _ _ (by positivity)
      _ = 120 * π ^ 2 := by ring
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  nlinarith

/-- **The chord bound.** -/
theorem abs_kf_chord {a b l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    |kf ((1 - l) * a + l * b)| ≤ (1 - l) * |kf a| + l * |kf b| + 2369 * (b - a) ^ 2 / 8 := by
  set M : ℝ := 2369
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * kf ((1 - l) * a + l * b) ≤ (1 - l) * |kf a| + l * |kf b| + M * (b - a) ^ 2 / 8 := by
    intro σ hσ
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set h : ℝ → ℝ := fun x => σ * kf x + M / 2 * ((x - a) * (x - b)) with hh
    set h1 : ℝ → ℝ := fun x => σ * kf1 x + M / 2 * (2 * x - a - b) with hh1
    set h2 : ℝ → ℝ := fun x => σ * kf2 x + M with hh2
    have hd : ∀ x, HasDerivAt h (h1 x) x := by
      intro x
      have e := (((hasDerivAt_id x).sub_const a).fun_mul ((hasDerivAt_id x).sub_const b)).const_mul
        (M / 2)
      exact (((hasDerivAt_kf x).const_mul σ).fun_add e).congr_deriv (by simp only [hh1, id_eq]; ring)
    have hd1 : ∀ x, HasDerivAt h1 (h2 x) x := by
      intro x
      have e := (((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b |>.const_mul (M / 2)
      exact (((hasDerivAt_kf1 x).const_mul σ).fun_add e).congr_deriv (by simp only [hh2]; ring)
    have hderiv : deriv h = h1 := funext fun x => (hd x).deriv
    have hderiv1 : deriv h1 = h2 := funext fun x => (hd1 x).deriv
    have hconv : ConvexOn ℝ Set.univ h := by
      apply convexOn_of_deriv2_nonneg convex_univ
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · rw [hderiv]; exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · intro x _
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
          hderiv, hderiv1, hh2]
        have h2b := abs_kf2_le x
        have : |σ * kf2 x| ≤ M := by rw [abs_mul, hσabs, one_mul]; exact h2b
        have := neg_abs_le (σ * kf2 x)
        linarith
    have hcv := hconv.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : 0 ≤ 1 - l) hl0
      (by ring : 1 - l + l = 1)
    simp only [smul_eq_mul, hh] at hcv
    have hσa : σ * kf a ≤ |kf a| := by
      calc σ * kf a ≤ |σ * kf a| := le_abs_self _
        _ = |kf a| := by rw [abs_mul, hσabs, one_mul]
    have hσb : σ * kf b ≤ |kf b| := by
      calc σ * kf b ≤ |σ * kf b| := le_abs_self _
        _ = |kf b| := by rw [abs_mul, hσabs, one_mul]
    have hquad : M / 2 * (((1 - l) * a + l * b - a) * ((1 - l) * a + l * b - b)) ≥
        -(M * (b - a) ^ 2 / 8) := by
      have : ((1 - l) * a + l * b - a) * ((1 - l) * a + l * b - b) = -(l * (1 - l)) * (b - a) ^ 2 := by
        ring
      rw [this]
      have hl : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
      have : 0 ≤ (b - a) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  rcases le_or_gt 0 (kf ((1 - l) * a + l * b)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    have := key 1 (Or.inl rfl)
    linarith
  · rw [abs_of_neg hneg]
    have := key (-1) (Or.inr rfl)
    linarith

/-! ### The Taylor enclosure of `cos` -/

/-- Real part of the exponential polynomial at `t i`. -/
lemma re_sum_exp_I (t : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (2 * n), ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Complex.add_re, Complex.add_re, ih, Finset.sum_range_succ]
    have hsq : ((t : ℂ) * Complex.I) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    have e1 : ((t : ℂ) * Complex.I) ^ (2 * n) / ((2 * n).factorial : ℂ) =
        (((-t ^ 2) ^ n / ((2 * n).factorial : ℝ) : ℝ) : ℂ) := by
      rw [pow_mul, hsq]; push_cast; ring
    have e2 : ((t : ℂ) * Complex.I) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) =
        (((-t ^ 2) ^ n * t / ((2 * n + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, hsq]; push_cast; ring
    rw [e1, e2, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    congr 1
    rw [neg_pow, ← pow_mul]

/-- `T₁₆(t) = ∑_{k<8} (-1)^k t^(2k)/(2k)!`, in Horner form. -/
noncomputable def taylorCos (t : ℝ) : ℝ :=
  let u := t ^ 2
  1 - u / 2 * (1 - u / 12 * (1 - u / 30 * (1 - u / 56 * (1 - u / 90 * (1 - u / 132 *
    (1 - u / 182))))))

lemma taylorCos_eq (t : ℝ) :
    taylorCos t = ∑ k ∈ Finset.range 8, (-1) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  simp only [taylorCos, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

/-- **Taylor enclosure.** `|cos t - T₁₆(t)| ≤ 2 |t|^16 / 16!` for `|t| ≤ 8`. -/
theorem cos_taylor {t : ℝ} (ht : |t| ≤ 8) :
    |Real.cos t - taylorCos t| ≤ 2 * |t| ^ 16 / (Nat.factorial 16 : ℝ) := by
  have hx : ‖(t : ℂ) * Complex.I‖ / (Nat.succ 16 : ℕ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have hb := Complex.exp_bound' hx
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  have hcos : Real.cos t = (Complex.exp ((t : ℂ) * Complex.I)).re :=
    (Complex.exp_ofReal_mul_I_re t).symm
  have hT : taylorCos t = (∑ m ∈ Finset.range 16, ((t : ℂ) * Complex.I) ^ m /
      (m.factorial : ℂ)).re := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, re_sum_exp_I, taylorCos_eq]
  rw [hcos, hT, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring

end ZeroFreePowers
