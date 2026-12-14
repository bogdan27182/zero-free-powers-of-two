import ZeroFreePowers.Sec6Thm65Pre

/-!
# Theorem 6.5: joint digits in the remote window

With `L = log₅ X`, `J = ⌊L^(3/2-ε)⌋`, `U = L^(2ε)` and `r log L ≤ c₃ U`, for distinct positions
`p₁, …, p_r ∈ [J, 2J)` (counted from `0` at the units digit) the digits of `2^n` at these positions,
for `n` uniform in a class modulo `P_k`, are within `O(exp(-c₄ U))` in total variation of `r`
independent uniform decimal digits. The statement below sums the absolute differences over the
`10^r` digit words; this sum is twice the total variation distance.
-/

namespace ZeroFreePowers

open Finset

/-- The powers of `L` used in the proof. -/
lemma L_facts {L ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hL1 : 1 ≤ L) :
    L ^ ((1 : ℝ) / 2 - ε) * L = L ^ ((3 : ℝ) / 2 - ε) ∧
    L / (L ^ ((1 : ℝ) / 2 - ε)) ^ 2 = L ^ (2 * ε) ∧
    L ^ ((3 : ℝ) / 2 - ε) = L ^ (2 * ε) * L ^ ((3 : ℝ) / 2 - 3 * ε) ∧
    L ^ ((1 : ℝ) / 2 - ε) ≤ Real.sqrt L ∧
    L ^ ((3 : ℝ) / 2 - ε) ≤ L ^ ((3 : ℝ) / 2) ∧
    L ^ (2 * ε) ≤ L := by
  have hLpos : 0 < L := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add_one hLpos.ne']
    congr 1
    ring
  · have e1 : (L ^ ((1 : ℝ) / 2 - ε)) ^ 2 = L ^ (1 - 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    have e2 : L ^ (2 * ε) * L ^ (1 - 2 * ε) = L := by
      rw [← Real.rpow_add hLpos]
      simp
    rw [e1, div_eq_iff (by positivity)]
    linarith
  · rw [← Real.rpow_add hLpos]
    congr 1
    ring
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · calc L ^ (2 * ε) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one L

/-- The exponents below `2J` are few. -/
lemma short_le {κ : ℝ} {X J P M : ℕ} {c₄ U : ℝ} (hX : 1 ≤ X) (hc₄ : 0 ≤ c₄) (hc₄1 : c₄ ≤ 1 / 2)
    (hc₄κ : c₄ ≤ 1 - κ) (hJ : (J : ℝ) ≤ 6 * Real.sqrt X) (hP : (P : ℝ) ≤ 4 * (X : ℝ) ^ κ)
    (hP1 : 1 ≤ P) (hM : (X : ℝ) / (2 * P) ≤ M) (hUL : U ≤ L5 X) :
    2 * (((2 * J : ℕ) : ℝ) / P + 1) ≤ 64 * Real.exp (-(c₄ * U)) * M := by
  set e := Real.exp (-(c₄ * U)) with he
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hcL : c₄ * U ≤ c₄ * L5 X := mul_le_mul_of_nonneg_left hUL hc₄
  have h1 : (X : ℝ) ^ (-(1 / 2 : ℝ)) ≤ e := by
    refine (rpow_neg_le_exp hX hc₄ one_pos (by rw [one_pow, div_one]; exact hc₄1)).trans ?_
    apply Real.exp_le_exp.2
    rw [one_pow, div_one]
    linarith
  have h2 : (X : ℝ) ^ (-(1 - κ)) ≤ e := by
    refine (rpow_neg_le_exp hX hc₄ one_pos (by rw [one_pow, div_one]; exact hc₄κ)).trans ?_
    apply Real.exp_le_exp.2
    rw [one_pow, div_one]
    linarith
  have hs : Real.sqrt X = (X : ℝ) ^ (-(1 / 2 : ℝ)) * X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hXpos.ne']
    norm_num
  have hk : (X : ℝ) ^ κ = (X : ℝ) ^ (-(1 - κ)) * X := by
    rw [← Real.rpow_add_one hXpos.ne']
    congr 1
    ring
  have hnum : 4 * (J : ℝ) + 2 * P ≤ 32 * e * X := by
    have a1 : Real.sqrt X ≤ e * X := by rw [hs]; exact mul_le_mul_of_nonneg_right h1 hXpos.le
    have a2 : (X : ℝ) ^ κ ≤ e * X := by rw [hk]; exact mul_le_mul_of_nonneg_right h2 hXpos.le
    linarith
  have hXP : (X : ℝ) / P ≤ 2 * M := by
    have : (X : ℝ) / (2 * P) = (X / P) / 2 := by field_simp
    linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  calc 2 * (((2 * J : ℕ) : ℝ) / P + 1) = (4 * J + 2 * P) / P := by
        push_cast
        field_simp
        ring
    _ ≤ (32 * e * X) / P := div_le_div_of_nonneg_right hnum hPpos.le
    _ = 32 * e * (X / P) := by ring
    _ ≤ 32 * e * (2 * M) := mul_le_mul_of_nonneg_left hXP (by positivity)
    _ = 64 * e * M := by ring

set_option maxHeartbeats 8000000 in
/-- **Theorem 6.5**, from Lemma 6.4. -/
theorem thm_6_5 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) :
    ∃ c₃ c₄ C : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a r : ℕ,
      (r : ℝ) * Real.log (L5 X) ≤ c₃ * L5 X ^ (2 * ε) →
      ∀ p : Fin r → ℕ, Function.Injective p →
        (∀ i, ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ ≤ p i ∧ p i < 2 * ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊) →
        ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
          |(((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
              ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) -
            ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card /
              10 ^ r| ≤
          C * Real.exp (-(c₄ * L5 X ^ (2 * ε))) *
            ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨A₁, c₀, C₀, hc₀, X₁, h64'⟩ := h64
  set C₀' := max C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  set m := min c₀ (1 / 2) with hm
  have hm0 : 0 < m := lt_min hc₀ (by norm_num)
  have hm2 : m ≤ 1 / 2 := min_le_right _ _
  have hκ' : 0 < 1 - κ := by linarith
  set c₄ := min (m / 4) (1 - κ) with hc₄
  have hc₄0 : 0 < c₄ := lt_min (by positivity) hκ'
  have hc₄m : c₄ ≤ m / 4 := min_le_left _ _
  have hc₄κ : c₄ ≤ 1 - κ := min_le_right _ _
  have hc₄2 : c₄ ≤ 1 / 2 := by linarith
  set Kc := (2 / m) ^ ⌈3 / (4 * ε)⌉₊ * (⌈3 / (4 * ε)⌉₊).factorial with hKc
  set Cmain := 28 * Real.exp 1 + 20 * (2 * C₀' + Real.exp 1) * Kc + C₀' + 2 with hCmain
  have hCmain0 : 0 ≤ Cmain := by positivity
  set A₂ := max A₁ 1 with hA₂
  set Lmin := max (max 3 (A₂ ^ (1 / (1 / 2 - ε)))) ((24 : ℝ) ^ (1 / (3 / 2 - 3 * ε))) with hLmin
  set T₀ : ℝ := max (max (X₁ : ℝ) ((192 : ℝ) ^ 2)) (max ((16 : ℝ) ^ (2 / (1 - κ))) ((5 : ℝ) ^ Lmin))
    with hT₀
  refine ⟨m / 16, c₄, Cmain + 64, by positivity, hc₄0, ⌈T₀⌉₊,
    fun X hX N₀ a r hr p hpinj hp => ?_⟩
  -- the thresholds
  have hXr : T₀ ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.2 hX)
  have hX1 : X₁ ≤ X := by
    have : (X₁ : ℝ) ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hXr
    exact_mod_cast this
  have hX192 : (192 : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hXr
  have hXk : (16 : ℝ) ^ (2 / (1 - κ)) ≤ X :=
    le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hXr
  have hX5 : (5 : ℝ) ^ Lmin ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hXr
  have hXpos : (0 : ℝ) < X := by linarith
  have hXge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXhalf : (16 : ℝ) ≤ (X : ℝ) ^ ((1 - κ) / 2) := by
    apply le_rpow_of_rpow_inv_le (by positivity) (by norm_num)
    rw [show 1 / ((1 - κ) / 2) = 2 / (1 - κ) by field_simp]
    exact hXk
  have hXfull : (16 : ℝ) ≤ (X : ℝ) ^ (1 - κ) := by
    have : (X : ℝ) ^ ((1 - κ) / 2) ≤ (X : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  set L := L5 X with hLdef
  have hLmin' : Lmin ≤ L := by
    rw [hLdef]; unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hLmin'
  have hLA : A₂ ^ (1 / (1 / 2 - ε)) ≤ L :=
    le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hLmin'
  have hL24 : (24 : ℝ) ^ (1 / (3 / 2 - 3 * ε)) ≤ L := le_trans (le_max_right _ _) hLmin'
  have hL1 : 1 ≤ L := by linarith
  have hlog : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ L by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  obtain ⟨hAL1, hLA2, hsplit, hAsq, hJ32, hUL⟩ := L_facts hε0 hε1 hL1
  set U := L ^ (2 * ε) with hU
  set A := L ^ ((1 : ℝ) / 2 - ε) with hA
  have hU1 : 1 ≤ U := Real.one_le_rpow hL1 (by positivity)
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hA2A : A₂ ≤ A :=
    le_rpow_of_rpow_inv_le (show (0 : ℝ) < 1 / 2 - ε by linarith) (by positivity) hLA
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA2A
  have hA0 : 0 ≤ A := by positivity
  have h24 : (24 : ℝ) ≤ L ^ ((3 : ℝ) / 2 - 3 * ε) :=
    le_rpow_of_rpow_inv_le (by linarith) (by norm_num) hL24
  -- `J`
  set J := ⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ with hJdef
  have hJOf : JOf A X = J := by
    unfold JOf
    rw [← hLdef, hAL1]
  have hJle : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2 - ε) := Nat.floor_le (by positivity)
  have hJge : L ^ ((3 : ℝ) / 2 - ε) - 1 < J := Nat.sub_one_lt_floor _
  have h24U : 24 * U ≤ L ^ ((3 : ℝ) / 2 - ε) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left h24 hU0
    linarith
  have hJU : U - 1 ≤ (J : ℝ) := by linarith
  have hJL : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2) := hJle.trans hJ32
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  -- `t` and `r`
  set t := ⌊U / 4⌋₊ with htdef
  have ht2 : (t : ℝ) ≤ U / 4 := Nat.floor_le (by positivity)
  have ht1 : U / 4 - 1 ≤ t := (Nat.sub_one_lt_floor _).le
  have hrU : (r : ℝ) ≤ m / 16 * U := by
    have : (r : ℝ) ≤ r * Real.log L := le_mul_of_one_le_right (Nat.cast_nonneg r) hlog
    linarith
  have hrU' : (r : ℝ) ≤ U / 32 := by
    have : m / 16 * U ≤ 1 / 32 * U := by
      have := mul_le_mul_of_nonneg_right hm2 hU0
      linarith
    linarith
  have hbig40 : 40 * t + 8 * r + 1 ≤ J := by
    have : (40 * t + 8 * r + 1 : ℝ) < J := by linarith
    exact_mod_cast this.le
  have ht : 2 * t + 1 ≤ J := by omega
  -- the class
  set k := kOf κ X with hk
  set P := period k with hP
  have hP1 : 1 ≤ P := one_le_period k
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hJsq : (J : ℝ) ≤ 6 * Real.sqrt X := by
    rw [← hJOf]
    exact J_le_sqrt hXge1 hA0 hAsq
  have hsq : (192 : ℝ) ≤ Real.sqrt X := by
    rw [show (192 : ℝ) = Real.sqrt (192 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX192
  have hX32J : 32 * (J : ℝ) ≤ X := by
    have : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
    nlinarith
  have hPle : (P : ℝ) ≤ 4 * (X : ℝ) ^ κ := period_le_rpow hκ0 hXge1
  have hX4P : 4 * (P : ℝ) ≤ X := by
    have e : (X : ℝ) = (X : ℝ) ^ (1 - κ) * (X : ℝ) ^ κ := by
      rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
    have hXκ : 0 ≤ (X : ℝ) ^ κ := by positivity
    nlinarith
  obtain ⟨n₀, M, hn₀, hMu, hMl, hin, hall⟩ :=
    class_param (N₀ := N₀) (X := X) (a := a) (B₀ := 2 * J) hP1
  have hMl' : (X : ℝ) / (2 * P) ≤ M := by
    have : (X : ℝ) / (2 * P) ≤ X / P - ((2 * J : ℕ) : ℝ) / P - 1 := by
      push_cast
      rw [show (X : ℝ) / P - 2 * J / P - 1 = (X - 2 * J - P) / P by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hMl'
    exact_mod_cast this
  set β := C₀' * Real.exp (-(c₀ * U)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hcU : c₀ * L5 X / A ^ 2 = c₀ * U := by
    show c₀ * L / A ^ 2 = c₀ * U
    rw [mul_div_assoc, hLA2]
  have hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M := by
    intro γ u h1 h2 h3
    have := h64' X hX1 A hA1 hAsq γ u M (by
        rw [hJOf]
        have : (J : ℝ) ≤ 2 * γ := by exact_mod_cast h1
        linarith) (by rw [hJOf]; exact h2) h3 hMl' hMu
    rw [hcU] at this
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  -- the words
  have hbig := big_of hbig40
  have hword : ∀ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
      |(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
          M / 10 ^ r| ≤
        M * (28 * r / 5 ^ t + 4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
          (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ J / 5 ^ (2 * J)) := by
    intro c hc
    have hc' : ∀ i, c i < 10 := fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hc i)
    have hw := word_error p c hpinj hp hc' hM0 (by omega : 2 * J ≤ n₀) ht hβ0 hbig hexp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    have e : (((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
        M / 10 ^ r = M * ((((range M).filter
          (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) / M - 1 / 10 ^ r) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hMr]
    apply mul_le_mul_of_nonneg_left _ hMr.le
    refine hw.trans ?_
    have : (10 : ℝ) ^ (J - r) / 5 ^ (2 * J) ≤ 10 ^ J / 5 ^ (2 * J) :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    linarith
  have hsum : ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
      |(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
          M / 10 ^ r| ≤ M * Cmain * Real.exp (-(c₄ * U)) := by
    refine (Finset.sum_le_sum hword).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_piFinset_ten]
    have han := analytic_65 (C₀ := C₀') (r := r) (J := J) (t := t) hε0 hc₀ hC₀'0 hL1 hlog hUL hr
      hJ1 hJU hJL ht1 ht2
    have hexp4 : Real.exp (-(m / 4 * U)) ≤ Real.exp (-(c₄ * U)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hc₄m hU0
      linarith
    have hM0' : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (10 : ℝ) ^ r * (M * (28 * r / 5 ^ t +
          4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
          (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ J / 5 ^ (2 * J)))
        = M * ((10 : ℝ) ^ r * (28 * r / 5 ^ t +
          4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
          (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ J / 5 ^ (2 * J))) := by ring
      _ ≤ M * (Cmain * Real.exp (-(m / 4 * U))) := mul_le_mul_of_nonneg_left han hM0'
      _ ≤ M * (Cmain * Real.exp (-(c₄ * U))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp4 hCmain0) hM0'
      _ = M * Cmain * Real.exp (-(c₄ * U)) := by ring
  -- the short exponents and the class size
  have hred := class_reduce (N₀ := N₀) (X := X) (a := a) (B₀ := 2 * J) hP1 p hin hall hn₀
  have hshort := short_le (κ := κ) hXge1 hc₄0.le hc₄2 hc₄κ hJsq hPle hP1 hMl' hUL
  have hginj : Function.Injective (fun h => n₀ + P * h) := by
    intro h h' e
    simp only at e
    exact Nat.eq_of_mul_eq_mul_left (show 0 < P by omega) (by omega)
  have hCM : (M : ℝ) ≤ ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card := by
    have hsub : (range M).image (fun h => n₀ + P * h) ⊆
        (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨h, hh, rfl⟩ := hn
      exact hin h (Finset.mem_range.1 hh)
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range] at h2
    exact_mod_cast h2
  have he0 : 0 ≤ Real.exp (-(c₄ * U)) := (Real.exp_pos _).le
  calc _ ≤ _ := hred
    _ ≤ M * Cmain * Real.exp (-(c₄ * U)) + 64 * Real.exp (-(c₄ * U)) * M := add_le_add hsum hshort
    _ = (Cmain + 64) * Real.exp (-(c₄ * U)) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCM (by positivity)

end ZeroFreePowers
