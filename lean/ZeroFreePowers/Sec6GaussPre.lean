import ZeroFreePowers.Sec6Cor66

/-!
# Corollary 6.6, the Gaussian limit: finite estimates

* `norm_expRem_le`: `‖exp(i y) - ∑_{k<K} (i y)^k / k!‖ ≤ |y|^K / K!` for real `y`.
* `charfun_taylor_one`, `charfun_compare`: two uniform averages of `exp(i t Z)` whose first `K`
  moments are close have close characteristic functions, up to the `K`-th moment.
* `binMom_le`: for even `K ≤ 9J/100`, `binMom J K ≤ 2 K! e^K (9J/(100K))^(K/2)`.
-/

namespace ZeroFreePowers

open Finset Complex

/-- The Taylor remainder of `exp(i y)`. -/
noncomputable def expRem (K : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (y * I) - ∑ k ∈ range K, ((y : ℂ) * I) ^ k / (k.factorial : ℂ)

lemma hasDerivAt_expRem (K : ℕ) (y : ℝ) :
    HasDerivAt (expRem (K + 1)) (I * expRem K y) y := by
  have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
  have h1 : HasDerivAt (fun y : ℝ => Complex.exp (y * I)) (Complex.exp (y * I) * I) y :=
    hlin.cexp
  have h2 : HasDerivAt (fun y : ℝ => ∑ k ∈ range (K + 1), ((y : ℂ) * I) ^ k / (k.factorial : ℂ))
      (∑ k ∈ range (K + 1), ((k : ℂ) * ((y : ℂ) * I) ^ (k - 1) * I) / (k.factorial : ℂ)) y := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hlin.pow k).div_const _
  have h3 : ∑ k ∈ range (K + 1), ((k : ℂ) * ((y : ℂ) * I) ^ (k - 1) * I) / (k.factorial : ℂ) =
      I * ∑ k ∈ range K, ((y : ℂ) * I) ^ k / (k.factorial : ℂ) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  have h4 := h1.sub h2
  rw [h3] at h4
  unfold expRem
  exact h4.congr_deriv (by ring)

lemma expRem_zero_at (K : ℕ) : expRem (K + 1) 0 = 0 := by
  unfold expRem
  rw [Finset.sum_range_succ']
  simp

lemma expRem_neg (K : ℕ) (y : ℝ) : expRem K (-y) = starRingEnd ℂ (expRem K y) := by
  unfold expRem
  rw [map_sub, ← Complex.exp_conj, map_sum]
  push_cast
  congr 1
  · congr 1
    simp [Complex.conj_ofReal]
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_div₀, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring

/-- **The Taylor bound for `exp(i y)`.** -/
lemma norm_expRem_le (K : ℕ) (y : ℝ) : ‖expRem K y‖ ≤ |y| ^ K / K.factorial := by
  induction K generalizing y with
  | zero =>
      unfold expRem
      simp [Complex.norm_exp_ofReal_mul_I]
  | succ K ih =>
      have hpos : ∀ y : ℝ, 0 ≤ y → ‖expRem (K + 1) y‖ ≤ |y| ^ (K + 1) / (K + 1).factorial := by
        intro y hy
        have hcont : ContinuousOn (expRem (K + 1)) (Set.Icc 0 y) :=
          fun x _ => (hasDerivAt_expRem K x).continuousAt.continuousWithinAt
        have hB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (K + 1) / ((K + 1).factorial : ℝ))
            (x ^ K / (K.factorial : ℝ)) x := by
          intro x
          refine ((hasDerivAt_pow (K + 1) x).div_const ((K + 1).factorial : ℝ)).congr_deriv ?_
          rw [Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          have hk : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
          field_simp
        have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
          (fun x _ => (hasDerivAt_expRem K x).hasDerivWithinAt)
          (B := fun x : ℝ => x ^ (K + 1) / ((K + 1).factorial : ℝ)) (B' := fun x : ℝ => x ^ K / K.factorial)
          (by rw [expRem_zero_at]; simp) hB (by
            intro x hx
            rw [norm_mul, Complex.norm_I, one_mul]
            have := ih x
            rwa [abs_of_nonneg hx.1] at this)
          (Set.right_mem_Icc.2 hy)
        rwa [abs_of_nonneg hy]
      rcases le_or_gt 0 y with hy | hy
      · exact hpos y hy
      · have := hpos (-y) (by linarith)
        rwa [expRem_neg, Complex.norm_conj, abs_neg] at this

/-- One uniform average of `exp(i t Z)` against its Taylor polynomial. -/
lemma charfun_taylor_one {α : Type*} (A : Finset α) (Z : α → ℝ) {K : ℕ} (hK : Even K) (t : ℝ) :
    ‖(1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * Z a * I) -
        ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) *
          (((1 / A.card : ℝ) * ∑ a ∈ A, Z a ^ k : ℝ) : ℂ)‖ ≤
      |t| ^ K / K.factorial * ((1 / A.card : ℝ) * ∑ a ∈ A, Z a ^ K) := by
  have key : ∀ a, Complex.exp (t * Z a * I) -
      ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((Z a : ℂ) ^ k) =
      expRem K (t * Z a) := by
    intro a
    unfold expRem
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hrw : (1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * Z a * I) -
      ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) *
        (((1 / A.card : ℝ) * ∑ a ∈ A, Z a ^ k : ℝ) : ℂ) =
      (1 / A.card : ℂ) * ∑ a ∈ A, expRem K (t * Z a) := by
    simp_rw [← key]
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 1
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrw]
  have hn : ‖(1 / A.card : ℂ)‖ = (1 / A.card : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [norm_mul, hn]
  calc (1 / A.card : ℝ) * ‖∑ a ∈ A, expRem K (t * Z a)‖
      ≤ (1 / A.card : ℝ) * ∑ a ∈ A, |t * Z a| ^ K / K.factorial :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun a _ => norm_expRem_le K _)) (by positivity)
    _ = |t| ^ K / K.factorial * ((1 / A.card : ℝ) * ∑ a ∈ A, Z a ^ K) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [abs_mul, mul_pow]
        simp only [hK.pow_abs]
        ring

/-- **Two averages with close moments have close characteristic functions.** -/
lemma charfun_compare {α β : Type*} (A : Finset α) (B : Finset β) (ZA : α → ℝ) (ZB : β → ℝ)
    {K : ℕ} (hK : Even K) {η : ℝ}
    (hη : ∀ k ≤ K, |(1 / A.card : ℝ) * ∑ a ∈ A, ZA a ^ k -
      (1 / B.card : ℝ) * ∑ b ∈ B, ZB b ^ k| ≤ η) (t : ℝ) :
    ‖(1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I) -
        (1 / B.card : ℂ) * ∑ b ∈ B, Complex.exp (t * ZB b * I)‖ ≤
      η * Real.exp |t| +
        |t| ^ K / K.factorial * (2 * ((1 / B.card : ℝ) * ∑ b ∈ B, ZB b ^ K)) := by
  set mA : ℕ → ℝ := fun k => (1 / A.card : ℝ) * ∑ a ∈ A, ZA a ^ k with hmA
  set mB : ℕ → ℝ := fun k => (1 / B.card : ℝ) * ∑ b ∈ B, ZB b ^ k with hmB
  have h1 := charfun_taylor_one A ZA hK t
  have h2 := charfun_taylor_one B ZB hK t
  have h3 : ‖∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mA k : ℝ) : ℂ) -
      ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ)‖ ≤
      ∑ k ∈ range K, |t| ^ k / k.factorial * η := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hη k (Finset.mem_range.1 hk).le) (by positivity)
  have h4 : ∑ k ∈ range K, |t| ^ k / k.factorial * η + |t| ^ K / K.factorial * η ≤
      η * Real.exp |t| := by
    have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hη 0 (Nat.zero_le _))
    rw [← Finset.sum_range_succ, ← Finset.sum_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hη0
    exact Real.sum_le_exp_of_nonneg (abs_nonneg t) (K + 1)
  have hAK : mA K ≤ mB K + η := by
    have := hη K le_rfl
    rw [abs_le] at this
    simp only [hmA, hmB]
    linarith
  have hfac : (0 : ℝ) ≤ |t| ^ K / K.factorial := by positivity
  have h5 : |t| ^ K / K.factorial * mA K ≤ |t| ^ K / K.factorial * mB K + |t| ^ K / K.factorial * η := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hAK hfac
  have htri : ‖(1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I) -
      (1 / B.card : ℂ) * ∑ b ∈ B, Complex.exp (t * ZB b * I)‖ ≤
      ‖(1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I) -
        ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mA k : ℝ) : ℂ)‖ +
      ‖∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mA k : ℝ) : ℂ) -
        ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ)‖ +
      ‖(1 / B.card : ℂ) * ∑ b ∈ B, Complex.exp (t * ZB b * I) -
        ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ)‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub
      ((1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I))
      (∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ))
      ((1 / B.card : ℂ) * ∑ b ∈ B, Complex.exp (t * ZB b * I))
    have h' := norm_sub_le_norm_sub_add_norm_sub
      ((1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I))
      (∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mA k : ℝ) : ℂ))
      (∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ))
    rw [norm_sub_rev (∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ))]
      at this
    linarith
  have h1' : ‖(1 / A.card : ℂ) * ∑ a ∈ A, Complex.exp (t * ZA a * I) -
      ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mA k : ℝ) : ℂ)‖ ≤
      |t| ^ K / K.factorial * mA K := h1
  have h2' : ‖(1 / B.card : ℂ) * ∑ b ∈ B, Complex.exp (t * ZB b * I) -
      ∑ k ∈ range K, ((t : ℂ) * I) ^ k / (k.factorial : ℂ) * ((mB k : ℝ) : ℂ)‖ ≤
      |t| ^ K / K.factorial * mB K := h2
  have : |t| ^ K / K.factorial * (2 * mB K) = 2 * (|t| ^ K / K.factorial * mB K) := by ring
  linarith

/-- **The moments of the independent model.** -/
lemma binMom_le {J K : ℕ} (hK : Even K) (hK1 : 1 ≤ K) (hJK : (K : ℝ) ≤ 9 / 100 * J) :
    binMom J K ≤ 2 * K.factorial * Real.exp K * (9 / 100 * J / K) ^ (K / 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hJr : (0 : ℝ) < 9 / 100 * J := lt_of_lt_of_le hKr hJK
  set lam := Real.sqrt (K / (9 / 100 * J)) with hlam
  have hlam2 : lam ^ 2 = K / (9 / 100 * J) := Real.sq_sqrt (by positivity)
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlam1 : lam ≤ 1 := by
    rw [hlam, Real.sqrt_le_one]
    rw [div_le_one hJr]
    exact hJK
  -- the exponential moments
  have hmgf : ∀ σ : ℝ, |σ| ≤ 1 →
      ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), Real.exp (σ * ∑ s, gz (w s)) ≤
        10 ^ J * Real.exp (9 / 100 * σ ^ 2 * J) := by
    intro σ hσ
    have hprod : ∀ w : Fin J → ℕ, Real.exp (σ * ∑ s, gz (w s)) = ∏ s, Real.exp (σ * gz (w s)) := by
      intro w
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin J => range 10)
      (f := fun _ v => Real.exp (σ * gz v)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hone : ∑ x ∈ range 10, Real.exp (σ * gz x) ≤ 10 * Real.exp (9 / 100 * σ ^ 2) := by
      have hq : ∀ x, Real.exp (σ * gz x) ≤ 1 + σ * gz x + (σ * gz x) ^ 2 := by
        intro x
        apply exp_le_quad
        rw [abs_mul]
        calc |σ| * |gz x| ≤ 1 * 1 := mul_le_mul hσ (abs_gz_le x) (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      calc ∑ x ∈ range 10, Real.exp (σ * gz x)
          ≤ ∑ x ∈ range 10, (1 + σ * gz x + (σ * gz x) ^ 2) := Finset.sum_le_sum fun x _ => hq x
        _ = 10 * (1 + 9 / 100 * σ ^ 2) := by
            simp [Finset.sum_range_succ, gz]
            ring
        _ ≤ 10 * Real.exp (9 / 100 * σ ^ 2) := by
            have := Real.add_one_le_exp (9 / 100 * σ ^ 2)
            linarith
    calc (∑ x ∈ range 10, Real.exp (σ * gz x)) ^ J ≤ (10 * Real.exp (9 / 100 * σ ^ 2)) ^ J :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hone J
      _ = 10 ^ J * Real.exp (9 / 100 * σ ^ 2 * J) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  -- the pointwise bound
  have hpt : ∀ y : ℝ, y ^ K ≤ K.factorial / lam ^ K * (Real.exp (lam * y) + Real.exp (-lam * y)) := by
    intro y
    have h1 := Real.pow_div_factorial_le_exp (x := |lam * y|) (abs_nonneg _) K
    have h2 : Real.exp |lam * y| ≤ Real.exp (lam * y) + Real.exp (-lam * y) := by
      rcases le_or_gt 0 (lam * y) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-lam * y)]
      · rw [abs_of_neg h, neg_mul]; linarith [Real.exp_pos (lam * y)]
    have hf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    have hlK : 0 < lam ^ K := by positivity
    have e : y ^ K = |lam * y| ^ K / lam ^ K := by
      rw [abs_mul, abs_of_pos hlam0, mul_pow]
      simp only [hK.pow_abs]
      field_simp
    rw [e]
    calc |lam * y| ^ K / lam ^ K = (|lam * y| ^ K / K.factorial) * (K.factorial / lam ^ K) := by
          field_simp
      _ ≤ (Real.exp (lam * y) + Real.exp (-lam * y)) * (K.factorial / lam ^ K) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = _ := by ring
  unfold binMom
  have hsum : ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), (∑ s, gz (w s)) ^ K ≤
      K.factorial / lam ^ K * (2 * (10 ^ J * Real.exp (9 / 100 * lam ^ 2 * J))) := by
    calc ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), (∑ s, gz (w s)) ^ K
        ≤ ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), K.factorial / lam ^ K *
            (Real.exp (lam * ∑ s, gz (w s)) + Real.exp (-lam * ∑ s, gz (w s))) :=
          Finset.sum_le_sum fun w _ => hpt _
      _ = K.factorial / lam ^ K *
            (∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), Real.exp (lam * ∑ s, gz (w s)) +
             ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), Real.exp (-lam * ∑ s, gz (w s))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ K.factorial / lam ^ K * (10 ^ J * Real.exp (9 / 100 * lam ^ 2 * J) +
            10 ^ J * Real.exp (9 / 100 * (-lam) ^ 2 * J)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (hmgf lam (by rw [abs_of_pos hlam0]; exact hlam1))
            (hmgf (-lam) (by rw [abs_neg, abs_of_pos hlam0]; exact hlam1))
      _ = K.factorial / lam ^ K * (2 * (10 ^ J * Real.exp (9 / 100 * lam ^ 2 * J))) := by
          rw [neg_sq]; ring
  have hJ0 : (J : ℝ) ≠ 0 := by
    intro h
    rw [h] at hJr
    norm_num at hJr
  have hexpK : 9 / 100 * lam ^ 2 * J = K := by
    rw [hlam2]
    field_simp
  have hlamK : lam ^ K = (K / (9 / 100 * J)) ^ (K / 2) := by
    obtain ⟨j, hj⟩ := hK
    have hK2 : K / 2 = j := by omega
    rw [hK2, ← hlam2, ← pow_mul]
    congr 1
    omega
  calc 1 / 10 ^ J * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), (∑ s, gz (w s)) ^ K
      ≤ 1 / 10 ^ J * (K.factorial / lam ^ K * (2 * (10 ^ J * Real.exp (9 / 100 * lam ^ 2 * J)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * K.factorial * Real.exp K * (1 / lam ^ K) := by
        rw [hexpK]
        field_simp
    _ = 2 * K.factorial * Real.exp K * (9 / 100 * J / K) ^ (K / 2) := by
        rw [hlamK, one_div, ← inv_pow, inv_div]

end ZeroFreePowers
