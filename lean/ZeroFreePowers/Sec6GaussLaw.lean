import ZeroFreePowers.Sec6GaussPre

/-!
# Corollary 6.6, the Gaussian limit: laws and characteristic functions

* `lawOn C Z`: the uniform distribution of `Z n` over a finite nonempty set `C`.
* `charFun_lawOn`: its characteristic function is `(1/|C|) ∑_{n ∈ C} exp(i t Z n)`.
* `charfun_bin`: for `J` independent uniform digits, the characteristic function of the
  standardized zero count is `φ((√J)⁻¹ t)^J`, where `φ` is that of one standardized digit.
* `bin_clt`: `φ((√J)⁻¹ t)^J → exp(-t²/2)`, from Mathlib's central limit theorem.
-/

namespace ZeroFreePowers

open Finset MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

/-- The uniform distribution of `Z n` for `n` in a finite set `C`. -/
noncomputable def lawOn (C : Finset ℕ) (Z : ℕ → ℝ) : Measure ℝ :=
  ((C.card : ENNReal)⁻¹) • ∑ n ∈ C, Measure.dirac (Z n)

lemma isProb_lawOn {C : Finset ℕ} (Z : ℕ → ℝ) (hC : C.Nonempty) :
    IsProbabilityMeasure (lawOn C Z) := by
  constructor
  unfold lawOn
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hC.ne_empty) (ENNReal.natCast_ne_top _)

lemma integral_lawOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Finset ℕ) (Z : ℕ → ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(lawOn C Z) = ((C.card : ℝ)⁻¹) • ∑ n ∈ C, f (Z n) := by
  unfold lawOn
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun n _ => integrable_dirac enorm_lt_top)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma charFun_lawOn (C : Finset ℕ) (Z : ℕ → ℝ) (t : ℝ) :
    charFun (lawOn C Z) t = (1 / C.card : ℂ) * ∑ n ∈ C, Complex.exp (t * Z n * I) := by
  rw [charFun_apply_real, integral_lawOn, Complex.real_smul]
  push_cast
  ring

/-- One standardized digit: `(1[x = 0] - 1/10) / (3/10)`. -/
noncomputable def digitLaw : Measure ℝ := lawOn (range 10) (fun x => gz x / (3 / 10))

instance : IsProbabilityMeasure digitLaw := isProb_lawOn _ ⟨0, by simp⟩

lemma charFun_digitLaw (s : ℝ) :
    charFun digitLaw s =
      (1 / 10 : ℂ) * ∑ x ∈ range 10, Complex.exp (((s * (gz x / (3 / 10)) : ℝ) : ℂ) * I) := by
  unfold digitLaw
  rw [charFun_lawOn, Finset.card_range]
  congr 1
  push_cast
  ring

/-- **The characteristic function of the independent model.** -/
lemma charfun_bin (J : ℕ) (t : ℝ) :
    (1 / (Fintype.piFinset (fun _ : Fin J => range 10)).card : ℂ) *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
        Complex.exp ((t : ℂ) * (((∑ s, gz (w s)) / (3 / 10 * Real.sqrt J) : ℝ) : ℂ) * I) =
    (charFun digitLaw ((Real.sqrt J)⁻¹ * t)) ^ J := by
  rw [charFun_digitLaw, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.card_range]
  have hexp : ∀ w : Fin J → ℕ,
      Complex.exp ((t : ℂ) * (((∑ s, gz (w s)) / (3 / 10 * Real.sqrt J) : ℝ) : ℂ) * I) =
      ∏ s, Complex.exp (((((Real.sqrt J)⁻¹ * t) * (gz (w s) / (3 / 10)) : ℝ) : ℂ) * I) := by
    intro w
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rcases eq_or_ne (Real.sqrt J : ℂ) 0 with h | h
    · rw [h]
      simp
    · field_simp
  simp_rw [hexp]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin J => range 10)
    (f := fun _ v => Complex.exp (((((Real.sqrt J)⁻¹ * t) * (gz v / (3 / 10)) : ℝ) : ℂ) * I)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  congr 1
  simp [one_div, inv_pow]

lemma integral_digitLaw_id : ∫ x, id x ∂digitLaw = 0 := by
  unfold digitLaw
  rw [integral_lawOn]
  simp [Finset.sum_range_succ, gz]
  norm_num

lemma integral_digitLaw_sq : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂digitLaw = 1 := by
  unfold digitLaw
  rw [integral_lawOn]
  simp [Finset.sum_range_succ, gz]
  norm_num

/-- **The central limit theorem for the independent model.** -/
lemma bin_clt (t : ℝ) :
    Tendsto (fun n : ℕ => (charFun digitLaw ((Real.sqrt n)⁻¹ * t)) ^ n) atTop
      (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := digitLaw) (X := id) aemeasurable_id
    integral_digitLaw_id integral_digitLaw_sq t
  rw [Measure.map_id] at h
  convert h using 2

end ZeroFreePowers
