import ZeroFreePowers.Sec6JointC

/-!
# Theorem 6.5, part E: the comparison for one digit word

For one progression `n₀ + P h`, `h < M`, distinct positions `pᵢ ∈ [J, 2J)` and digits `cᵢ`,
`word_error` bounds the difference between the proportion of `h` for which `2^(n₀ + P h)` has
digit `cᵢ` at every `pᵢ` and `10^-r`. The smoothing width is `H = 25^t` and the safety margin at
position `pᵢ` is `5^(pᵢ + 1 - t)`.
-/

namespace ZeroFreePowers

open Finset

/-- The exact indicator of the digit word in terms of the residues `xᵢ`. -/
noncomputable def indP {r : ℕ} (J : ℕ) (p c : Fin r → ℕ) (z : ℕ) : ℝ :=
  ∏ i, (if xI J (p i) z ∈ Ico (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) then (1 : ℝ) else 0)

lemma indP_eq {r J : ℕ} (p c : Fin r → ℕ) (hp : ∀ i, p i < 2 * J) (z : ℕ) :
    indP J p c z = if ∀ i, digit (2 ^ (2 * J) * z) (p i) = c i then 1 else 0 := by
  unfold indP
  rw [Fintype.prod_boole]
  have hiff : (∀ i, xI J (p i) z ∈ Ico (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))) ↔
      ∀ i, digit (2 ^ (2 * J) * z) (p i) = c i :=
    forall_congr' (fun i => (digit_iff_mem (hp i)).symm)
  by_cases h : ∀ i, digit (2 ^ (2 * J) * z) (p i) = c i
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- The smoothing error summed over a finite set of points. -/
lemma sum_abs_indP_sub_le {r J t : ℕ} (p c : Fin r → ℕ) (hp : ∀ i, J ≤ p i ∧ p i < 2 * J)
    (hc : ∀ i, c i < 10) (ht : 2 * t + 1 ≤ J) (S : Finset ℕ) (y : ℕ → ℕ) :
    ∑ h ∈ S, |indP J p c (y h) - Fsm J (25 ^ t) p c (y h)| ≤
      ∑ i, (((S.filter (fun h => ¬ Safe (5 ^ (p i + 1)) (5 ^ (p i + 1 - t))
        (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) (xI J (p i) (y h)))).card : ℝ)) +
      S.card * (r * (8 / 5 ^ t)) := by
  have hHQ : ∀ i, 25 ^ t ≤ 5 ^ (p i + 1) := by
    intro i
    rw [show (25 : ℕ) ^ t = 5 ^ (2 * t) by rw [pow_mul]; norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by have := hp i; omega)
  have hH : 1 ≤ 25 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have hD : ∀ i, 1 ≤ 5 ^ (p i + 1 - t) := fun i => Nat.one_le_pow _ _ (by norm_num)
  have hterm : ∀ i, 8 * ((5 ^ (p i + 1) : ℕ) : ℝ) /
      (((25 ^ t : ℕ) : ℝ) * ((5 ^ (p i + 1 - t) : ℕ) : ℝ)) = 8 / 5 ^ t := by
    intro i
    have e : ((25 ^ t : ℕ) : ℝ) * ((5 ^ (p i + 1 - t) : ℕ) : ℝ) = 5 ^ (p i + 1) * 5 ^ t := by
      push_cast
      rw [show (25 : ℝ) ^ t = 5 ^ t * 5 ^ t by rw [← mul_pow]; norm_num, mul_assoc, ← pow_add,
        show t + (p i + 1 - t) = p i + 1 by have := hp i; omega]
      ring
    rw [e]
    push_cast
    field_simp
  calc ∑ h ∈ S, |indP J p c (y h) - Fsm J (25 ^ t) p c (y h)|
      ≤ ∑ h ∈ S, ∑ i, ((if Safe (5 ^ (p i + 1)) (5 ^ (p i + 1 - t)) (lo (p i + 1) 1 (c i))
          (lo (p i + 1) 1 (c i + 1)) (xI J (p i) (y h)) then (0 : ℝ) else 1) + 8 / 5 ^ t) := by
        apply Finset.sum_le_sum
        intro h _
        have := prod_sub_Fsm_le (J := J) p c hc hH hHQ (fun i => 5 ^ (p i + 1 - t)) hD (y h)
        simp only [hterm] at this
        exact this
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro i _
          rw [Finset.natCast_card_filter]
          apply Finset.sum_congr rfl
          intro h _
          split_ifs <;> simp_all
        · ring

/-- **The comparison for one digit word.** -/
lemma word_error {r J t M n₀ P : ℕ} {β : ℝ} (p c : Fin r → ℕ) (hpinj : Function.Injective p)
    (hp : ∀ i, J ≤ p i ∧ p i < 2 * J) (hc : ∀ i, c i < 10) (hM : 0 < M) (hn₀ : 2 * J ≤ n₀)
    (ht : 2 * t + 1 ≤ J) (hβ0 : 0 ≤ β)
    (hbig : ((r * 25 ^ t * 10 ^ J : ℕ) : ℤ) ^ 2 < 5 ^ (3 * J))
    (hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    |(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) / M -
        1 / 10 ^ r| ≤
      28 * r / 5 ^ t + 4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
        (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ (J - r) / 5 ^ (2 * J) := by
  have hJ1 : 1 ≤ J := by omega
  have hp' : ∀ i, p i < 2 * J := fun i => (hp i).2
  set H := 25 ^ t with hHdef
  set y : ℕ → ℕ := fun h => 2 ^ (n₀ + P * h - 2 * J) with hy
  have hpow : ∀ h, 2 ^ (n₀ + P * h) = 2 ^ (2 * J) * y h := by
    intro h
    simp only [hy]
    rw [← pow_add]
    congr 1
    omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hQ2 : (0 : ℝ) < (5 : ℝ) ^ (2 * J) := by positivity
  have h5t : (0 : ℝ) < (5 : ℝ) ^ t := by positivity
  have hb : ∀ i, lo (p i + 1) 1 (c i + 1) ≤ 5 ^ (p i + 1) := by
    intro i
    have := lo_mono (j := p i + 1) (m := 1) (show c i + 1 ≤ 10 ^ 1 by have := hc i; omega)
    rwa [lo_top] at this
  have hab : ∀ i, lo (p i + 1) 1 (c i) ≤ lo (p i + 1) 1 (c i + 1) := fun i => lo_mono (by omega)
  have hDQ : ∀ i, 5 ^ (p i + 1 - t) ≤ 5 ^ (p i + 1) :=
    fun i => Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
  have h2H : ∀ i, 2 * H ≤ 5 ^ (p i + 1) := by
    intro i
    have e : 5 ^ (p i + 1) = 5 ^ (2 * t) * 5 ^ (p i + 1 - 2 * t) := by
      rw [← pow_add]; congr 1; have := hp i; omega
    have h1 : 5 ≤ 5 ^ (p i + 1 - 2 * t) :=
      Nat.le_self_pow (by have := hp i; omega) 5
    rw [e, hHdef, show (25 : ℕ) ^ t = 5 ^ (2 * t) by rw [pow_mul]; norm_num]
    nlinarith [Nat.one_le_pow (2 * t) 5 (by norm_num)]
  -- the sample count
  have hcount : (((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) =
      ∑ h ∈ range M, indP J p c (y h) := by
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro h _
    rw [indP_eq p c hp', hpow]
  -- the uniform count
  set Uc := ((range (5 ^ (2 * J))).filter
    (fun y => ∀ i, digit (2 ^ (2 * J) * y) (p i) = c i)).card with hUc
  have hUcount : (Uc : ℝ) = ∑ z ∈ range (5 ^ (2 * J)), indP J p c z := by
    rw [hUc, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro z _
    rw [indP_eq p c hp']
  have hrJ : r ≤ J := by
    have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin r))) (t := Ico J (2 * J)) p
      (by intro i _; simp only [Finset.coe_Ico, Set.mem_Ico]; exact hp i)
      (by intro i _ i' _ h; exact hpinj h)
    rw [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at h
    omega
  set E := (1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2)) with hE
  have hfrac : ∀ i, ((5 ^ (p i + 1 - t) : ℕ) : ℝ) / 5 ^ (p i + 1) = 1 / 5 ^ t := by
    intro i
    push_cast
    rw [show (5 : ℝ) ^ (p i + 1) = 5 ^ (p i + 1 - t) * 5 ^ t by
      rw [← pow_add]; congr 1; have := hp i; omega]
    field_simp
  -- the first term: the sample
  have hT1 : |(1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h))| ≤
      14 * r / 5 ^ t + 4 * r * E := by
    have hs := sum_abs_indP_sub_le p c hp hc ht (range M) y
    have hunsafe : ∀ i, (((range M).filter (fun h => ¬ Safe (5 ^ (p i + 1)) (5 ^ (p i + 1 - t))
        (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) (xI J (p i) (y h)))).card : ℝ) ≤
        M * (6 / 5 ^ t) + 4 * (E * M) := by
      intro i
      have := card_unsafe_sample (β := β) (P := P) (M := M) (n₀ := n₀) (D := 5 ^ (p i + 1 - t))
        hJ1 (hp i).1 (hp i).2 hn₀ (hab i) (hb i) (hDQ i) hexp
      rw [abs_of_nonneg hβ0] at this
      calc _ ≤ _ := this
        _ = _ := by
          rw [mul_div_assoc, hfrac i, hE]
          ring
    calc |(1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h))|
        = (1 / M) * |∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h))| := by
          rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (1 / M) * ∑ h ∈ range M, |indP J p c (y h) - Fsm J H p c (y h)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / M) * (∑ _i : Fin r, (M * (6 / 5 ^ t) + 4 * (E * M)) + M * (r * (8 / 5 ^ t))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine hs.trans ?_
          rw [Finset.card_range]
          exact add_le_add_left (Finset.sum_le_sum fun i _ => hunsafe i) _
      _ = 14 * r / 5 ^ t + 4 * r * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
  -- the third term: the uniform residues
  have hT3 : |(1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z)| ≤
      14 * r / 5 ^ t := by
    have hs := sum_abs_indP_sub_le p c hp hc ht (range (5 ^ (2 * J))) id
    have hunsafe : ∀ i, (((range (5 ^ (2 * J))).filter (fun h => ¬ Safe (5 ^ (p i + 1))
        (5 ^ (p i + 1 - t)) (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
        (xI J (p i) (id h)))).card : ℝ) ≤ 5 ^ (2 * J) * (6 / 5 ^ t) := by
      intro i
      have := card_unsafe_unif (J := J) (p := p i) (D := 5 ^ (p i + 1 - t)) (hp i).2 (hab i) (hb i)
      have e : ((5 ^ (2 * J - p i - 1) * (6 * 5 ^ (p i + 1 - t)) : ℕ) : ℝ) =
          5 ^ (2 * J) * (6 / 5 ^ t) := by
        push_cast
        rw [show (5 : ℝ) ^ (2 * J) = 5 ^ (2 * J - p i - 1) * 5 ^ (p i + 1 - t) * 5 ^ t by
          rw [← pow_add, ← pow_add]; congr 1; have := hp i; omega]
        field_simp
      calc _ ≤ ((5 ^ (2 * J - p i - 1) * (6 * 5 ^ (p i + 1 - t)) : ℕ) : ℝ) := by
            exact_mod_cast this
        _ = _ := e
    calc |(1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z)|
        = (1 / 5 ^ (2 * J)) * |∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z)| := by
          rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (1 / 5 ^ (2 * J)) * ∑ z ∈ range (5 ^ (2 * J)), |indP J p c (id z) - Fsm J H p c (id z)| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl
          intro z _
          rw [abs_sub_comm]
          rfl
      _ ≤ (1 / 5 ^ (2 * J)) * (∑ _i : Fin r, ((5 : ℝ) ^ (2 * J) * (6 / 5 ^ t)) +
            (5 : ℝ) ^ (2 * J) * (r * (8 / 5 ^ t))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine hs.trans ?_
          rw [Finset.card_range]
          push_cast
          exact add_le_add_left (Finset.sum_le_sum fun i _ => hunsafe i) _
      _ = 14 * r / 5 ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
  -- the second term: the Fourier comparison
  have hT2 : |(1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
      (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z| ≤
      (4 * (1 + Real.log (H : ℕ))) ^ r * β := by
    have hbig' : ((r * H * 10 ^ J : ℕ) : ℤ) ^ 2 < 5 ^ (3 * J) := hbig
    have hMK : ∀ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H),
        |MK J p K| < 5 ^ (2 * J) := by
      intro K hK
      have h1 := abs_MK_le p hp hK
      have h2 : ((r * H * 10 ^ J : ℕ) : ℤ) < 5 ^ (2 * J) := by
        by_contra hcon
        push Not at hcon
        have h3 := pow_le_pow_left₀ (by positivity) hcon 2
        have h4 : (5 : ℤ) ^ (3 * J) ≤ (5 ^ (2 * J)) ^ 2 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      push_cast at h2
      linarith
    have hβK := expsum_MK (β := β) p hp hn₀ hM hbig' hexp
    have := avg_Fsm_sub_le hM p c hp' y hβ0 hMK hβK
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hβ0
    calc ∏ i : Fin r, ∑ j ∈ range H, ∑ j' ∈ range H,
          ‖coef (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) j j'‖
        ≤ ∏ _i : Fin r, 4 * (1 + Real.log H) :=
          Finset.prod_le_prod
            (fun i _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
            (fun i _ => sum_norm_coef_le hH (h2H i) (hab i) (hb i))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the fourth term: the uniform model
  have hT4 : |(Uc : ℝ) / 5 ^ (2 * J) - 1 / 10 ^ r| ≤ 10 ^ (J - r) / 5 ^ (2 * J) := by
    have h := card_digits_unif p c hpinj hp hc
    have e : (10 : ℝ) ^ (J - r) * ((5 : ℝ) ^ (2 * J) / 10 ^ J) / 5 ^ (2 * J) = 1 / 10 ^ r := by
      rw [show (10 : ℝ) ^ J = 10 ^ (J - r) * 10 ^ r by rw [← pow_add]; congr 1; omega]
      field_simp
    rw [← e, ← sub_div, abs_div, abs_of_pos hQ2]
    exact div_le_div_of_nonneg_right h hQ2.le
  have hdecomp : (((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) /
        M - 1 / 10 ^ r =
      (1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h)) +
      ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z) +
      (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z) +
      ((Uc : ℝ) / 5 ^ (2 * J) - 1 / 10 ^ r) := by
    rw [hcount, hUcount, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  have t1 := abs_add_le ((1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h)) +
      ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z) +
      (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z))
    ((Uc : ℝ) / 5 ^ (2 * J) - 1 / 10 ^ r)
  have t2 := abs_add_le ((1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h)) +
      ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z))
    ((1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), (Fsm J H p c z - indP J p c z))
  have t3 := abs_add_le ((1 / M : ℝ) * ∑ h ∈ range M, (indP J p c (y h) - Fsm J H p c (y h)))
    ((1 / M : ℝ) * ∑ h ∈ range M, Fsm J H p c (y h) -
        (1 / 5 ^ (2 * J) : ℝ) * ∑ z ∈ range (5 ^ (2 * J)), Fsm J H p c z)
  have e28 : (28 : ℝ) * r / 5 ^ t = 14 * r / 5 ^ t + 14 * r / 5 ^ t := by ring
  rw [e28]
  linarith

end ZeroFreePowers
