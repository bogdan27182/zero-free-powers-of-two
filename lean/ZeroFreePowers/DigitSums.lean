import ZeroFreePowers.Fibres

/-!
# Exponential sums over zero-free words (Section 2.3)

`e(x) = exp(2πix)`, `K(x) = |∑_{d=1}^9 e(dx)|`, and for `m ≥ 0`, `0 ≤ z` and real `t`,
`W_m(z,t) = ∏_{i=1}^m K((z+t)/10^i)/10`.

* `norm_sum_zfw`: `|∑_{v ∈ 𝒟^m} e((h+t) v/10^m)| = 10^m W_m(h,t)`, where `𝒟^m` is the set of
  zero-free `m`-digit words.
* `Wt_add`: the factorization `W_{w+m}(z₁ + 10^w z₂, t) = W_w(z₁,t) W_m(z₂, (z₁+t)/10^w)` for
  `z₁ < 10^w` (equation (2.3) of the paper).
* `Kf_eq`: `K(x) = |1 + 2 ∑_{d=1}^4 cos 2πdx|`.
-/

namespace ZeroFreePowers

open Real Complex Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_intCast (n : ℤ) : ex n = 1 := by
  unfold ex
  rw [show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma ex_natCast (n : ℕ) : ex n = 1 := by
  have := ex_intCast n
  simpa using this

lemma ex_add_intCast (x : ℝ) (n : ℤ) : ex (x + n) = ex x := by
  rw [ex_add, ex_intCast, mul_one]

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp

/-- `e(x) + e(-x) = 2 cos 2πx`. -/
lemma ex_add_ex_neg (x : ℝ) : ex x + ex (-x) = 2 * Real.cos (2 * π * x) := by
  unfold ex
  push_cast
  rw [Complex.cos]
  ring_nf

/-- The kernel `K(x) = |∑_{d=1}^9 e(dx)|`. -/
noncomputable def Kf (x : ℝ) : ℝ := ‖∑ d ∈ (Icc 1 9 : Finset ℕ), ex ((d : ℝ) * x)‖

lemma Kf_nonneg (x : ℝ) : 0 ≤ Kf x := norm_nonneg _

lemma Kf_le_nine (x : ℝ) : Kf x ≤ 9 := by
  unfold Kf
  calc ‖∑ d ∈ (Icc 1 9 : Finset ℕ), ex ((d : ℝ) * x)‖
        ≤ ∑ d ∈ (Icc 1 9 : Finset ℕ), ‖ex ((d : ℝ) * x)‖ := norm_sum_le _ _
    _ = 9 := by simp [norm_ex]

lemma Kf_add_intCast (x : ℝ) (n : ℤ) : Kf (x + n) = Kf x := by
  unfold Kf
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_add, show (d : ℝ) * (n : ℝ) = ((d * n : ℤ) : ℝ) by push_cast; ring, ex_add_intCast]

lemma Kf_add_natCast (x : ℝ) (n : ℕ) : Kf (x + n) = Kf x := by
  have := Kf_add_intCast x n
  simpa using this

/-- A sum over the nine nonzero digits. -/
lemma sum_Icc_one_nine {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ (Icc 1 9 : Finset ℕ), f d = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ]

/-- `K(x) = |1 + 2 ∑_{d=1}^4 cos 2πdx|`. -/
lemma Kf_eq (x : ℝ) : Kf x = |1 + 2 * (Real.cos (2 * π * x) + Real.cos (2 * π * (2 * x)) +
    Real.cos (2 * π * (3 * x)) + Real.cos (2 * π * (4 * x)))| := by
  unfold Kf
  have hc : ∀ k : ℝ, ex (k * x) + ex (-(k * x)) = ((2 * Real.cos (2 * π * (k * x)) : ℝ) : ℂ) := by
    intro k
    rw [ex_add_ex_neg]
    push_cast
    ring
  have hshift : ∀ k : ℝ, ex (5 * x) * (ex (k * x) + ex (-(k * x))) =
      ex ((5 + k) * x) + ex ((5 - k) * x) := by
    intro k
    rw [mul_add, ← ex_add, ← ex_add]
    congr 2 <;> ring
  have hsum : ∑ d ∈ (Icc 1 9 : Finset ℕ), ex ((d : ℝ) * x) =
      ex (5 * x) * ((1 + 2 * (Real.cos (2 * π * x) + Real.cos (2 * π * (2 * x)) +
        Real.cos (2 * π * (3 * x)) + Real.cos (2 * π * (4 * x))) : ℝ) : ℂ) := by
    rw [sum_Icc_one_nine]
    have e1 := hshift 1
    have e2 := hshift 2
    have e3 := hshift 3
    have e4 := hshift 4
    rw [hc] at e1 e2 e3 e4
    have e5 : ex (5 * x) * (1 : ℂ) = ex (5 * x) := mul_one _
    push_cast at e1 e2 e3 e4 ⊢
    norm_num at e1 e2 e3 e4 ⊢
    linear_combination -(e1 + e2 + e3 + e4)
  rw [hsum, norm_mul, norm_ex, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### Zero-free words and the product formula -/

/-- The zero-free `m`-digit words. -/
def zfw (m : ℕ) : Finset ℕ := (range (10 ^ m)).filter (ZeroFreeWord m)

lemma mem_zfw {m v : ℕ} : v ∈ zfw m ↔ ZeroFreeWord m v := by
  unfold zfw
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Sums over zero-free words of length `m + 1`, by the units digit. -/
lemma sum_zfw_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ v ∈ zfw (m + 1), f v = ∑ d ∈ Icc 1 9, ∑ v ∈ zfw m, f (d + 10 * v) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 + 10 * p.2) (fun v => (v % 10, v / 10))
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, mem_zfw] at hp ⊢
    obtain ⟨⟨h1, h9⟩, hz⟩ := hp
    rw [zeroFreeWord_succ]
    refine ⟨by omega, ?_⟩
    rwa [show (p.1 + 10 * p.2) / 10 = p.2 by omega]
  · intro v hv
    simp only [Finset.mem_product, Finset.mem_Icc, mem_zfw] at hv ⊢
    rw [zeroFreeWord_succ] at hv
    exact ⟨⟨by omega, by omega⟩, hv.2⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    ext
    · show (p.1 + 10 * p.2) % 10 = p.1
      omega
    · show (p.1 + 10 * p.2) / 10 = p.2
      omega
  · intro v _
    simp only
    omega
  · intro p _
    rfl

/-- **The product formula.** `∑_{v ∈ 𝒟^m} e(xv) = ∏_{i<m} ∑_{d=1}^9 e(x d 10^i)`. -/
lemma sum_zfw_ex (m : ℕ) (x : ℝ) :
    ∑ v ∈ zfw m, ex (x * v) =
      ∏ i ∈ range m, ∑ d ∈ (Icc 1 9 : Finset ℕ), ex ((d : ℝ) * (x * 10 ^ i)) := by
  induction m generalizing x with
  | zero =>
    rw [show zfw 0 = {0} by decide]
    simp [ex_zero]
  | succ m ih =>
    rw [sum_zfw_succ, Finset.prod_range_succ']
    have h : ∀ d : ℕ, ∑ v ∈ zfw m, ex (x * ((d + 10 * v : ℕ) : ℝ)) =
        ex ((d : ℝ) * (x * 10 ^ 0)) * ∑ v ∈ zfw m, ex ((10 * x) * v) := by
      intro d
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [← ex_add]
      congr 1
      push_cast
      ring
    simp_rw [h, ih (10 * x), ← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    rw [pow_succ]
    ring

/-- The weights `W_m(z,t) = ∏_{i=1}^m K((z+t)/10^i)/10`. -/
noncomputable def Wt (m z : ℕ) (t : ℝ) : ℝ := ∏ i ∈ range m, Kf ((z + t) / 10 ^ (i + 1)) / 10

lemma Wt_zero (z : ℕ) (t : ℝ) : Wt 0 z t = 1 := by simp [Wt]

lemma Wt_nonneg (m z : ℕ) (t : ℝ) : 0 ≤ Wt m z t :=
  Finset.prod_nonneg fun i _ => div_nonneg (Kf_nonneg _) (by norm_num)

lemma Wt_le_one (m z : ℕ) (t : ℝ) : Wt m z t ≤ 1 := by
  apply Finset.prod_le_one (fun i _ => div_nonneg (Kf_nonneg _) (by norm_num))
  intro i _
  have := Kf_le_nine ((z + t) / 10 ^ (i + 1))
  rw [div_le_one (by norm_num)]
  linarith

/-- **Digit sums.** `|∑_{v ∈ 𝒟^m} e((h+t)v/10^m)| = 10^m W_m(h,t)`. -/
theorem norm_sum_zfw (m h : ℕ) (t : ℝ) :
    ‖∑ v ∈ zfw m, ex ((h + t) / 10 ^ m * v)‖ = 10 ^ m * Wt m h t := by
  rw [sum_zfw_ex, norm_prod]
  have h1 : ∀ i ∈ range m, ‖∑ d ∈ (Icc 1 9 : Finset ℕ), ex ((d : ℝ) * ((h + t) / 10 ^ m * 10 ^ i))‖
      = Kf ((h + t) / 10 ^ m * 10 ^ i) := fun _ _ => rfl
  rw [Finset.prod_congr rfl h1]
  have h2 : 10 ^ m * Wt m h t = ∏ i ∈ range m, Kf ((h + t) / 10 ^ (i + 1)) := by
    unfold Wt
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    field_simp
  rw [h2, ← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
  congr 2
  omega

/-- **The factorization (2.3).** -/
theorem Wt_add (w m z₁ z₂ : ℕ) (t : ℝ) :
    Wt (w + m) (z₁ + 10 ^ w * z₂) t = Wt w z₁ t * Wt m z₂ ((z₁ + t) / 10 ^ w) := by
  unfold Wt
  rw [Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    have : ((z₁ + 10 ^ w * z₂ : ℕ) + t) / (10 : ℝ) ^ (i + 1) =
        (z₁ + t) / 10 ^ (i + 1) + ((10 ^ (w - (i + 1)) * z₂ : ℕ) : ℝ) := by
      push_cast
      rw [show (10 : ℝ) ^ w = 10 ^ (w - (i + 1)) * 10 ^ (i + 1) by
        rw [← pow_add]; congr 1; omega]
      field_simp
      ring
    rw [this, Kf_add_natCast]
  · apply Finset.prod_congr rfl
    intro i _
    congr 2
    push_cast
    rw [pow_add]
    field_simp
    ring

end ZeroFreePowers
