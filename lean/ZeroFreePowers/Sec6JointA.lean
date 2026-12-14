import ZeroFreePowers.Sec6JointPre

/-!
# Theorem 6.5, part A: the smoothed product and its frequencies

For distinct positions `p i < 2J` and digits `c i`, the digit of `2^(2J) y` at `p i` is
`⌊10 xᵢ / 5^(pᵢ+1)⌋` with `xᵢ = 2^(2J - pᵢ - 1) y mod 5^(pᵢ+1)` (`digit_eq_xI`). Replacing each
digit indicator by its Fejér smoothing gives `Fsm`, a trigonometric polynomial in `y / 5^(2J)` with
integer frequencies `M_K = ∑ᵢ (jᵢ - j'ᵢ) 10^(2J - pᵢ - 1)` (`Fsm_eq`). Its average along any
sequence differs from its average over all residues modulo `5^(2J)` by at most
`(∏ᵢ ∑ |coefᵢ|) · max_{M_K ≠ 0} |average of e(M_K y / 5^(2J))|` (`avg_Fsm_sub_le`).
-/

namespace ZeroFreePowers

open Finset

/-- `xᵢ`, the residue that determines the digit at position `p`. -/
def xI (J p y : ℕ) : ℕ := 2 ^ (2 * J - p - 1) * y % 5 ^ (p + 1)

lemma digit_eq_xI {J p : ℕ} (hp : p < 2 * J) (y : ℕ) :
    digit (2 ^ (2 * J) * y) p = 10 * xI J p y / 5 ^ (p + 1) := by
  unfold digit xI
  have h := digits_block_gen (j := p + 1) (m := 1) (by omega) (2 ^ (2 * J - p - 1) * y)
  rw [show p + 1 - 1 = p by omega, pow_one, ← mul_assoc, ← pow_add,
    show p + 1 + (2 * J - p - 1) = 2 * J by omega] at h
  exact h

lemma ex_xI {J p : ℕ} (hp : p < 2 * J) (y : ℕ) (τ : ℤ) :
    ex ((τ * xI J p y : ℤ) / 5 ^ (p + 1)) =
      ex ((τ * 10 ^ (2 * J - p - 1) * y : ℤ) / 5 ^ (2 * J)) := by
  have hQ : 0 < 5 ^ (p + 1) := by positivity
  have e1 : ((τ * xI J p y : ℤ) : ℝ) / 5 ^ (p + 1) = ((τ * xI J p y : ℤ) : ℝ) / ((5 ^ (p + 1) : ℕ) : ℝ) := by
    push_cast; ring
  have e2 : ((τ * (2 ^ (2 * J - p - 1) * y : ℕ) : ℤ) : ℝ) / ((5 ^ (p + 1) : ℕ) : ℝ) =
      ((τ * 10 ^ (2 * J - p - 1) * y : ℤ) : ℝ) / 5 ^ (2 * J) := by
    have h5 : (5 : ℝ) ^ (2 * J) = 5 ^ (p + 1) * 5 ^ (2 * J - p - 1) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [h5, show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
    field_simp
  rw [e1, ex_int_div_mod hQ, ← e2, ex_int_div_mod hQ (τ * ((2 ^ (2 * J - p - 1) * y : ℕ) : ℤ))]
  congr 3
  have hx : ((xI J p y : ℕ) : ℤ) ≡ ((2 ^ (2 * J - p - 1) * y : ℕ) : ℤ) [ZMOD ((5 ^ (p + 1) : ℕ) : ℤ)] := by
    unfold xI
    rw [Int.natCast_mod]
    exact Int.mod_modEq _ _
  exact hx.mul_left τ

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, ex (f i) = ex (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ex_add]

/-- The frequency `M_K`. -/
def MK {r : ℕ} (J : ℕ) (p : Fin r → ℕ) (K : Fin r → ℕ × ℕ) : ℤ :=
  ∑ i, (((K i).1 : ℤ) - (K i).2) * 10 ^ (2 * J - p i - 1)

/-- The smoothed product. -/
noncomputable def Fsm {r : ℕ} (J H : ℕ) (p c : Fin r → ℕ) (y : ℕ) : ℝ :=
  ∏ i, smooth (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) (xI J (p i) y)

/-- The coefficient of a frequency tuple. -/
noncomputable def coefK {r : ℕ} (H : ℕ) (p c : Fin r → ℕ) (K : Fin r → ℕ × ℕ) : ℂ :=
  ∏ i, coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) (K i).1 (K i).2

/-- **The smoothed product as a trigonometric polynomial.** -/
lemma Fsm_eq {r J H : ℕ} (p c : Fin r → ℕ) (hp : ∀ i, p i < 2 * J) (y : ℕ) :
    (Fsm J H p c y : ℂ) = ∑ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H),
      coefK H p c K * ex ((MK J p K * y : ℤ) / 5 ^ (2 * J)) := by
  unfold Fsm
  push_cast
  have hfac : ∀ i, (smooth (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
      (xI J (p i) y) : ℂ) = ∑ k ∈ range H ×ˢ range H,
        coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) k.1 k.2 *
          ex (((((k.1 : ℤ) - k.2) * 10 ^ (2 * J - p i - 1)) * y : ℤ) / 5 ^ (2 * J)) := by
    intro i
    rw [smooth_eq, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    have := ex_xI (hp i) y (((k.1 : ℤ) - k.2))
    push_cast at this ⊢
    rw [this]
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [Finset.prod_mul_distrib, ex_sum]
  unfold coefK MK
  congr 2
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]

lemma sum_norm_coefK {r H : ℕ} (p c : Fin r → ℕ) :
    ∑ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H), ‖coefK H p c K‖ =
      ∏ i : Fin r, ∑ j ∈ range H, ∑ j' ∈ range H,
        ‖coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) j j'‖ := by
  unfold coefK
  simp_rw [norm_prod]
  rw [← Finset.prod_univ_sum (fun _ : Fin r => range H ×ˢ range H) (fun i k =>
    ‖coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) k.1 k.2‖)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_product]

/-- **Average along a sequence against the average over all residues.** -/
lemma avg_Fsm_sub_le {r J H M : ℕ} (hM : 0 < M) (p c : Fin r → ℕ) (hp : ∀ i, p i < 2 * J)
    (y : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hMK : ∀ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H),
      |MK J p K| < 5 ^ (2 * J))
    (hβ : ∀ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H), MK J p K ≠ 0 →
      ‖(1 / M : ℂ) * ∑ h ∈ range M, ex ((MK J p K * y h : ℤ) / 5 ^ (2 * J))‖ ≤ β) :
    |(1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z| ≤
      (∏ i : Fin r, ∑ j ∈ range H, ∑ j' ∈ range H,
        ‖coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) j j'‖) * β := by
  set T := Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H) with hT
  have hQ : 0 < 5 ^ (2 * J) := by positivity
  -- the complex identity
  have hS : ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) : ℂ) =
      ∑ K ∈ T, coefK H p c K * ((1 / M : ℂ) * ∑ h ∈ range M, ex ((MK J p K * y h : ℤ) / 5 ^ (2 * J))) := by
    rw [Complex.ofReal_sum]
    simp_rw [Fsm_eq p c hp]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K _
    rw [← Finset.mul_sum]
    push_cast
    ring
  have hU : ((1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z : ℂ) =
      ∑ K ∈ T, coefK H p c K * (if MK J p K = 0 then 1 else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [Fsm_eq p c hp]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K hK
    rw [← Finset.mul_sum]
    have horth : ∑ z ∈ range (5 ^ (2 * J)), ex ((MK J p K * z : ℤ) / 5 ^ (2 * J)) =
        if MK J p K = 0 then ((5 ^ (2 * J) : ℕ) : ℂ) else 0 := by
      have := sum_ex_int_orth hQ (MK J p K)
      push_cast at this ⊢
      rw [this]
      congr 1
      apply propext
      constructor
      · intro hd
        have hlt := hMK K hK
        obtain ⟨k, hk⟩ := hd
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using hk
        · exfalso
          have : (5 : ℤ) ^ (2 * J) ≤ |MK J p K| := by
            rw [hk, abs_mul]
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
            have h5 : (0 : ℤ) < 5 ^ (2 * J) := by positivity
            rw [abs_of_pos h5]
            nlinarith
          linarith
      · intro h; rw [h]; exact dvd_zero _
    rw [horth]
    split_ifs
    · push_cast; field_simp
    · simp
  -- the difference
  have hdiff : ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
      (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z : ℂ) =
      ∑ K ∈ T.filter (fun K => MK J p K ≠ 0), coefK H p c K *
        ((1 / M : ℂ) * ∑ h ∈ range M, ex ((MK J p K * y h : ℤ) / 5 ^ (2 * J))) := by
    rw [hS, hU, ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro K _
    by_cases h : MK J p K = 0
    · rw [if_neg (not_not.2 h), if_pos h, h]
      simp only [zero_mul, Int.cast_zero, zero_div, ex_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
      ring
    · rw [if_pos h, if_neg h]
      ring
  have hreal := congrArg (fun z : ℂ => ‖z‖) hdiff
  have hcast : ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
      (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z : ℂ) =
      (((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z : ℝ) : ℂ) := by
    push_cast; ring

  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hreal
  rw [hreal]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_norm_coefK]
  calc ∑ K ∈ T.filter (fun K => MK J p K ≠ 0), ‖coefK H p c K *
        ((1 / M : ℂ) * ∑ h ∈ range M, ex ((MK J p K * y h : ℤ) / 5 ^ (2 * J)))‖
      ≤ ∑ K ∈ T.filter (fun K => MK J p K ≠ 0), ‖coefK H p c K‖ * β := by
        apply Finset.sum_le_sum
        intro K hK
        rw [Finset.mem_filter] at hK
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hβ K hK.1 hK.2) (norm_nonneg _)
    _ ≤ (∑ K ∈ T, ‖coefK H p c K‖) * β := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun K _ _ => mul_nonneg (norm_nonneg _) hβ0)

end ZeroFreePowers
