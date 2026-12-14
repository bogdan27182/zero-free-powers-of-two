import ZeroFreePowers.Sec6Class
import ZeroFreePowers.MainTheorem

/-!
# Theorem 6.1 (word frequencies in a window), from Lemma 6.4

`thm_6_1`: fix `0 < κ < 1`, a word length `d ≥ 1` and `0 < δ ≤ 1`, and assume Lemma 6.4 for `κ`.
There are `A₀, c > 0, C` such that for all large `X`, all `A₀ ≤ A ≤ √L` (`L = log₅ X`),
`J = ⌊A L⌋`, every interval of `X` exponents and every class modulo `P_k` (`k = ⌊κ L⌋`), all but
at most `C J exp(-c L/A²)` of the class have every `d`-digit word with frequency within `δ` of
`10^-d` in the positions `J, …, 2J - 1` of `2^n`.
-/

namespace ZeroFreePowers

open Finset

lemma le_rpow_of_rpow_inv_le {X B t : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hX : B ^ (1 / t) ≤ X) :
    B ≤ X ^ t := by
  have h : (B ^ (1 / t)) ^ t = B := by
    rw [← Real.rpow_mul hB, one_div_mul_cancel ht.ne', Real.rpow_one]
  calc B = (B ^ (1 / t)) ^ t := h.symm
    _ ≤ X ^ t := Real.rpow_le_rpow (by positivity) hX ht.le

lemma L5_nonneg {X : ℕ} (hX : 1 ≤ X) : 0 ≤ L5 X := by
  unfold L5
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hX)

lemma five_rpow_L5 {X : ℕ} (hX : 1 ≤ X) (t : ℝ) : (5 : ℝ) ^ (t * L5 X) = (X : ℝ) ^ t := by
  unfold L5
  rw [mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < X by omega))]

lemma period_le_rpow {κ : ℝ} (hκ : 0 < κ) {X : ℕ} (hX : 1 ≤ X) :
    (period (kOf κ X) : ℝ) ≤ 4 * (X : ℝ) ^ κ := by
  unfold period
  have hk : (kOf κ X : ℝ) ≤ κ * L5 X := Nat.floor_le (mul_nonneg hκ.le (L5_nonneg hX))
  have h1 : (5 : ℝ) ^ (kOf κ X - 1) ≤ 5 ^ kOf κ X := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (5 : ℝ) ^ kOf κ X ≤ 5 ^ (κ * L5 X) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  rw [five_rpow_L5 hX] at h2
  push_cast
  linarith

lemma J_le_sqrt {A : ℝ} {X : ℕ} (hX : 1 ≤ X) (hA0 : 0 ≤ A) (hA : A ≤ Real.sqrt (L5 X)) :
    (JOf A X : ℝ) ≤ 6 * Real.sqrt X := by
  have hL0 := L5_nonneg hX
  have hXr : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hJ : (JOf A X : ℝ) ≤ A * L5 X := Nat.floor_le (mul_nonneg hA0 hL0)
  have hL : L5 X ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have := logb_le_rpow_div (X := (X : ℝ)) hXr (ε := 1 / 3) (by norm_num)
    unfold L5
    linarith [show (X : ℝ) ^ ((1 : ℝ) / 3) / (1 / 3) = 3 * (X : ℝ) ^ ((1 : ℝ) / 3) by ring]
  have hL3 : L5 X ^ 3 ≤ 36 * X := by
    have h1 : L5 X ^ 3 ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hL0 hL 3
    have h2 : (3 * (X : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 27 * X := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXr]
      norm_num
    linarith
  calc (JOf A X : ℝ) ≤ A * L5 X := hJ
    _ ≤ Real.sqrt (L5 X) * L5 X := mul_le_mul_of_nonneg_right hA hL0
    _ = Real.sqrt (L5 X ^ 3) := by
        rw [show L5 X ^ 3 = L5 X * L5 X ^ 2 by ring, Real.sqrt_mul hL0, Real.sqrt_sq hL0]
    _ ≤ Real.sqrt (36 * X) := Real.sqrt_le_sqrt hL3
    _ = 6 * Real.sqrt X := by
        rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma rpow_neg_le_exp {X : ℕ} (hX : 1 ≤ X) {c A t : ℝ} (hc : 0 ≤ c) (hA : 0 < A)
    (hct : c / A ^ 2 ≤ t) : (X : ℝ) ^ (-t) ≤ Real.exp (-(c * L5 X / A ^ 2)) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.rpow_def_of_pos hXpos]
  apply Real.exp_le_exp.2
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have h5 := log_five_ge_one
  have hL : L5 X = Real.log X / Real.log 5 := rfl
  have hL' : L5 X ≤ Real.log X := by
    rw [hL]; exact div_le_self hlog h5
  have e : c * L5 X / A ^ 2 = c / A ^ 2 * L5 X := by ring
  rw [e]
  have h1 : c / A ^ 2 * L5 X ≤ t * Real.log X := by
    have hL0 : 0 ≤ L5 X := L5_nonneg hX
    calc c / A ^ 2 * L5 X ≤ t * L5 X := mul_le_mul_of_nonneg_right hct hL0
      _ ≤ t * Real.log X := by
          have ht : 0 ≤ t := le_trans (by positivity) hct
          exact mul_le_mul_of_nonneg_left hL' ht
  linarith

lemma card_bad_le_card (N₀ X P a d J : ℕ) (δ : ℝ) :
    (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ¬ GoodWindow d δ J (2 ^ n))).card : ℝ) ≤
      ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card := by
  have : (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ¬ GoodWindow d δ J (2 ^ n)) ⊆
      (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  exact_mod_cast Finset.card_le_card this

/-- The simplification of the explicit bound. -/
lemma explicit_simplify {d m J q M : ℕ} {θ c₀ c₁ C₀' L A : ℝ} (hd : 1 ≤ d) (hJ : 1 ≤ J)
    (hqJ : q ≤ J) (hC₀' : 0 ≤ C₀')
    (h105 : (10 : ℝ) ^ m ≤ 5 ^ J)
    (he1 : Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4)) ≤
      Real.exp (3 * θ ^ 2 / 4) * Real.exp (-(c₁ * L / A ^ 2)))
    (hfive : (1 / 5 : ℝ) ^ (J / 2) ≤ Real.exp (-(c₀ * L / A ^ 2)))
    (h10e : (10 : ℝ) ^ m * Real.exp (-(c₀ * L / A ^ 2)) ≤ Real.exp (-(c₁ * L / A ^ 2))) :
    (q : ℝ) * 10 ^ d * (2 * d * 10 ^ m * Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4))) *
        (M * (1 / 10 ^ m + 1 / 5 ^ J) + (1 + 4 * J) *
          (2 * |C₀' * Real.exp (-(c₀ * L / A ^ 2))| + (1 / 5 : ℝ) ^ (J / 2)) * M) ≤
      10 ^ d * (2 * d) * (2 * Real.exp (3 * θ ^ 2 / 4) + 5 * (2 * C₀' + 1)) * (J : ℝ) ^ 2 *
        Real.exp (-(c₁ * L / A ^ 2)) * M := by
  set ε := Real.exp (-(c₀ * L / A ^ 2)) with hε
  set E := Real.exp (-(c₁ * L / A ^ 2)) with hE
  set e := Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4)) with he
  have hε0 : 0 < ε := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  have he0 : 0 < e := Real.exp_pos _
  have he_le1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ θ ^ 2 * ((m - d + 1) / d : ℕ) / 4 := by positivity
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h10 : (0 : ℝ) < 10 ^ m := by positivity
  have h5 : (0 : ℝ) < 5 ^ J := by positivity
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hqr : (q : ℝ) ≤ J := by exact_mod_cast hqJ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_of_nonneg (by positivity)]
  have hA : 10 ^ m * (M * (1 / 10 ^ m + 1 / 5 ^ J)) ≤ 2 * (M : ℝ) := by
    have : (10 : ℝ) ^ m * (1 / 10 ^ m + 1 / 5 ^ J) = 1 + 10 ^ m / 5 ^ J := by field_simp
    have h' : (10 : ℝ) ^ m / 5 ^ J ≤ 1 := by rw [div_le_one h5]; exact h105
    calc (10 : ℝ) ^ m * (M * (1 / 10 ^ m + 1 / 5 ^ J)) = M * (10 ^ m * (1 / 10 ^ m + 1 / 5 ^ J)) := by
          ring
      _ ≤ M * 2 := by rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = 2 * M := by ring
  have hB : 10 ^ m * ((1 + 4 * (J : ℝ)) * (2 * (C₀' * ε) + (1 / 5 : ℝ) ^ (J / 2)) * M) ≤
      5 * J * (2 * C₀' + 1) * E * M := by
    have h1 : 2 * (C₀' * ε) + (1 / 5 : ℝ) ^ (J / 2) ≤ (2 * C₀' + 1) * ε := by nlinarith
    have h2 : (1 + 4 * (J : ℝ)) ≤ 5 * J := by linarith
    calc (10 : ℝ) ^ m * ((1 + 4 * (J : ℝ)) * (2 * (C₀' * ε) + (1 / 5 : ℝ) ^ (J / 2)) * M)
        ≤ 10 ^ m * ((5 * J) * ((2 * C₀' + 1) * ε) * M) := by
          apply mul_le_mul_of_nonneg_left _ h10.le
          apply mul_le_mul_of_nonneg_right _ hM0
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 5 * J * (2 * C₀' + 1) * (10 ^ m * ε) * M := by ring
      _ ≤ 5 * J * (2 * C₀' + 1) * E * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          exact mul_le_mul_of_nonneg_left h10e (by positivity)
  calc (q : ℝ) * 10 ^ d * (2 * d * 10 ^ m * e) *
        (M * (1 / 10 ^ m + 1 / 5 ^ J) + (1 + 4 * J) * (2 * (C₀' * ε) + (1 / 5 : ℝ) ^ (J / 2)) * M)
      = q * 10 ^ d * (2 * d) * (e * (10 ^ m * (M * (1 / 10 ^ m + 1 / 5 ^ J))) +
          e * (10 ^ m * ((1 + 4 * (J : ℝ)) * (2 * (C₀' * ε) + (1 / 5 : ℝ) ^ (J / 2)) * M))) := by
        ring
    _ ≤ q * 10 ^ d * (2 * d) * (Real.exp (3 * θ ^ 2 / 4) * E * (2 * M) +
          1 * (5 * J * (2 * C₀' + 1) * E * M)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul he1 hA (by positivity) (by positivity)
        · exact mul_le_mul he_le1 hB (by positivity) (by norm_num)
    _ ≤ J * 10 ^ d * (2 * d) * (J * (2 * Real.exp (3 * θ ^ 2 / 4) + 5 * (2 * C₀' + 1)) * E * M) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hqr (by positivity)
        · have hx : 0 ≤ Real.exp (3 * θ ^ 2 / 4) * E * M := by positivity
          have hy : 0 ≤ (2 * C₀' + 1) * E * M := by positivity
          nlinarith
    _ = _ := by ring

/-- The final case analysis of Theorem 6.1. -/
lemma final_case {bad Ccl J e' K Cfin : ℝ} (hbad1 : bad ≤ Ccl)
    (hbad2 : bad ≤ 20 * J * e' * Ccl + K * J ^ 2 * e' ^ 2 * Ccl) (hC0 : 0 ≤ Ccl) (hJ : 1 ≤ J)
    (he : 0 < e') (hK : 0 ≤ K) (hCf : K + 20 ≤ Cfin) :
    bad ≤ Cfin * J * e' * Ccl := by
  rcases le_or_gt (J * e') 1 with hJe | hJe
  · have h0 : 0 ≤ J * e' := by positivity
    have h1 : J ^ 2 * e' ^ 2 ≤ J * e' := by nlinarith
    have h2 : K * J ^ 2 * e' ^ 2 * Ccl ≤ K * J * e' * Ccl := by
      have := mul_le_mul_of_nonneg_left h1 hK
      have := mul_le_mul_of_nonneg_right this hC0
      linarith
    have h3 : (K + 20) * (J * e' * Ccl) ≤ Cfin * (J * e' * Ccl) :=
      mul_le_mul_of_nonneg_right hCf (by positivity)
    nlinarith
  · have h0 : 0 ≤ J * e' * Ccl := by positivity
    have : Ccl ≤ J * e' * Ccl := le_mul_of_one_le_left hC0 hJe.le
    nlinarith

set_option maxHeartbeats 8000000 in
/-- **Theorem 6.1**, from Lemma 6.4. -/
theorem thm_6_1 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ A₀ c C : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ A : ℝ, A₀ ≤ A → A ≤ Real.sqrt (L5 X) →
      ∀ N₀ a : ℕ,
        (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
            ¬ GoodWindow d δ (JOf A X) (2 ^ n))).card : ℝ) ≤
          C * JOf A X * Real.exp (-(c * L5 X / A ^ 2)) *
            ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨A₁, c₀, C₀, hc₀, X₁, h64'⟩ := h64
  set C₀' := max C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  set θ := δ / 4 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set c₂ := c₀ / (4 * Real.log 10) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set c₁ := min (θ ^ 2 * c₂ / (4 * d)) (3 * c₀ / 4) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  set c := c₁ / 2 with hc
  have hc0 : 0 < c := by positivity
  set K := 10 ^ d * (2 * d) * (2 * Real.exp (3 * θ ^ 2 / 4) + 5 * (2 * C₀' + 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  set Cs := Real.exp (c * (8 * d / δ + 1) / c₂) with hCs
  set Cfin := K + 20 + Cs with hCfin
  have hCs0 : 0 < Cs := Real.exp_pos _
  have hCf0 : 0 ≤ Cfin := by rw [hCfin]; linarith
  have hκ' : 0 < 1 - κ := by linarith
  set A₀ := max (max (max A₁ (2 * d + 1)) (16 * c₂ / δ + 1))
    (max (4 * c₀ + 1) (2 * c / (1 - κ) + 1)) with hA₀
  set T₀ : ℝ := max (max ((X₁ : ℕ) : ℝ) (625 : ℝ)) (max ((192 : ℝ) ^ 2) ((16 : ℝ) ^ (2 / (1 - κ))))
    with hT₀
  set X₀ := ⌈T₀⌉₊ with hX₀
  refine ⟨A₀, c, Cfin, hc0, X₀, fun X hX A hA hAL N₀ a => ?_⟩
  -- the thresholds
  have hXr : T₀ ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.2 hX)
  have hX1 : X₁ ≤ X := by
    have : (X₁ : ℝ) ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hXr
    exact_mod_cast this
  have hX625 : (625 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hXr
  have hX192 : (192 : ℝ) ^ 2 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hXr
  have hXk : (16 : ℝ) ^ (2 / (1 - κ)) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hXr
  have hXge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXpos : (0 : ℝ) < X := by linarith
  have hXhalf : (16 : ℝ) ≤ (X : ℝ) ^ ((1 - κ) / 2) := by
    apply le_rpow_of_rpow_inv_le (by positivity) (by norm_num)
    rw [show 1 / ((1 - κ) / 2) = 2 / (1 - κ) by field_simp]
    exact hXk
  have hXfull : (16 : ℝ) ≤ (X : ℝ) ^ (1 - κ) := by
    have : (X : ℝ) ^ ((1 - κ) / 2) ≤ (X : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  set L := L5 X with hLdef
  have hL4 : 4 ≤ L := by
    rw [hLdef]; unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    have e : (5 : ℝ) ^ (4 : ℝ) = 625 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [e]; exact hX625
  -- the constants in `A`
  have hA1 : A₁ ≤ A := le_trans (by simp [hA₀]) hA
  have hAd : 2 * d + 1 ≤ A := le_trans (by simp [hA₀]) hA
  have hAc₂ : 16 * c₂ / δ + 1 ≤ A := le_trans (by simp [hA₀]) hA
  have hAc₀ : 4 * c₀ + 1 ≤ A := le_trans (by simp [hA₀]) hA
  have hAc : 2 * c / (1 - κ) + 1 ≤ A := le_trans (by simp [hA₀]) hA
  have hA1' : 1 ≤ A := by linarith [show (0 : ℝ) ≤ 2 * d from by positivity]
  have hApos : 0 < A := by linarith
  have hA3 : A ≤ A ^ 3 := by simpa using pow_le_pow_right₀ hA1' (show 1 ≤ 3 by norm_num)
  have hA2 : A ≤ A ^ 2 := by simpa using pow_le_pow_right₀ hA1' (show 1 ≤ 2 by norm_num)
  -- the sizes
  set J := JOf A X with hJdef
  set k := kOf κ X with hk
  set P := period k with hP
  have hP1 : 1 ≤ P := one_le_period k
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hJle : (J : ℝ) ≤ A * L := Nat.floor_le (by positivity)
  have hJge : A * L - 1 < J := Nat.sub_one_lt_floor _
  have hAL4 : 4 ≤ A * L := by nlinarith
  have hAL12 : 12 ≤ A * L := by
    have : (3 : ℝ) ≤ A := by linarith
    nlinarith
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJ2d : 2 * d ≤ J := by
    have : (2 * d : ℝ) ≤ J := by nlinarith
    exact_mod_cast this
  have hJsq : (J : ℝ) ≤ 6 * Real.sqrt X := J_le_sqrt hXge1 hApos.le hAL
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
  -- the exponential factor
  set e' := Real.exp (-(c * L / A ^ 2)) with he'
  have he'0 : 0 < e' := Real.exp_pos _
  have hcA : c / A ^ 2 ≤ (1 - κ) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * c / (1 - κ) ≤ A ^ 2 := by linarith
    rw [div_le_iff₀ hκ'] at this
    nlinarith
  have he'X : (X : ℝ) ^ (-((1 - κ) / 2)) ≤ e' := rpow_neg_le_exp hXge1 hc0.le hApos hcA
  -- the class
  set Ccl := ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card with hCcl
  have hbadC := card_bad_le_card N₀ X P a d J δ
  -- the block length
  set m := ⌊c₂ * L / A ^ 2⌋₊ with hm
  have hmle : (m : ℝ) ≤ c₂ * L / A ^ 2 := Nat.floor_le (by positivity)
  have hmge : c₂ * L / A ^ 2 < m + 1 := Nat.lt_floor_add_one _
  rcases lt_or_ge (m : ℝ) (8 * d / δ) with hsmall | hlarge
  · -- small block length: the bound is trivial
    have hLA : c * L / A ^ 2 < c * (8 * d / δ + 1) / c₂ := by
      have h1 : c₂ * L / A ^ 2 < 8 * d / δ + 1 := by linarith
      have h2 : L / A ^ 2 < (8 * d / δ + 1) / c₂ := by
        rw [lt_div_iff₀ hc₂0]
        have : c₂ * L / A ^ 2 = L / A ^ 2 * c₂ := by ring
        linarith
      have : c * L / A ^ 2 = c * (L / A ^ 2) := by ring
      rw [this, mul_div_assoc]
      exact mul_lt_mul_of_pos_left h2 hc0
    have hCse : 1 ≤ Cs * e' := by
      rw [hCs, he', ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hCcl0 : (0 : ℝ) ≤ Ccl := Nat.cast_nonneg _
    have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    calc _ ≤ (Ccl : ℝ) := hbadC
      _ ≤ (Cs * e') * Ccl := le_mul_of_one_le_left hCcl0 hCse
      _ ≤ Cfin * J * e' * Ccl := by
          have h1 : Cs * e' ≤ Cfin * J * e' := by
            have : Cs ≤ Cfin * J := by
              have : Cs ≤ Cfin := by rw [hCfin]; linarith
              exact this.trans (le_mul_of_one_le_right hCf0 hJr)
            exact mul_le_mul_of_nonneg_right this he'0.le
          exact mul_le_mul_of_nonneg_right h1 hCcl0
  -- large block length
  have hm8 : (8 * d / δ : ℝ) ≤ m := hlarge
  have hdm : d ≤ m := by
    have : (d : ℝ) ≤ m := by
      have : (d : ℝ) ≤ 8 * d / δ := by
        rw [le_div_iff₀ hδ0]; nlinarith
      linarith
    exact_mod_cast this
  have hm1r : (1 : ℝ) ≤ m := by
    have : (1 : ℝ) ≤ d := hdr
    have : (d : ℝ) ≤ m := by exact_mod_cast hdm
    linarith
  have hJm : 8 * (m : ℝ) / δ ≤ J := by
    have h1 : (8 * m : ℝ) / δ ≤ 8 * (c₂ * L / A ^ 2) / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le
      linarith
    have h2 : 8 * (c₂ * L / A ^ 2) / δ ≤ A * L / 2 := by
      rw [div_le_iff₀ hδ0]
      have hL0 : 0 ≤ L := by linarith
      have : 16 * c₂ / δ ≤ A ^ 3 := by linarith
      rw [div_le_iff₀ hδ0] at this
      have e1 : 8 * (c₂ * L / A ^ 2) = 8 * c₂ * L / A ^ 2 := by ring
      rw [e1, div_le_iff₀ (by positivity)] at *
      nlinarith
    have h3 : A * L / 2 ≤ J := by linarith
    linarith
  have hm2J : 2 * m ≤ J := by
    have : (2 * m : ℝ) ≤ J := by
      have : (2 * m : ℝ) ≤ 8 * m / δ := by
        rw [le_div_iff₀ hδ0]; nlinarith
      linarith
    exact_mod_cast this
  have hwin : θ + 2 * m / J + 2 * (d - 1 : ℝ) / m ≤ δ := by
    have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    have hmr : (0 : ℝ) < m := by linarith
    have h1 : 2 * (m : ℝ) / J ≤ δ / 4 := by
      rw [div_le_iff₀ hJr]
      have := hJm
      rw [div_le_iff₀ hδ0] at this
      nlinarith
    have h2 : 2 * (d - 1 : ℝ) / m ≤ δ / 4 := by
      rw [div_le_iff₀ hmr]
      have := hm8
      rw [div_le_iff₀ hδ0] at this
      nlinarith
    rw [hθ]; linarith
  -- the exponential sums
  set ε := Real.exp (-(c₀ * L / A ^ 2)) with hε
  have hexp : ∀ M : ℕ, (X : ℝ) / P - (8 * J : ℕ) / P - 1 ≤ M → (M : ℝ) ≤ X / P + 1 →
      ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
        ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ (C₀' * ε) * M := by
    intro M hMl hMu γ u h1 h2 h3
    have hMl' : (X : ℝ) / (2 * P) ≤ M := by
      have : (X : ℝ) / (2 * P) ≤ X / P - (8 * J : ℕ) / P - 1 := by
        push_cast
        rw [show (X : ℝ) / P - 8 * J / P - 1 = (X - 8 * J - P) / P by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have := h64' X hX1 A hA1 hAL γ u M (by
        have : (J : ℝ) ≤ 2 * γ := by exact_mod_cast h1
        linarith) h2 h3 hMl' hMu
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  obtain ⟨M, hMC, hbad⟩ := class_bad_explicit (P := P) (N₀ := N₀) (X := X) (a := a) (J := J)
    (m := m) (d := d) (θ := θ) (δ := δ) (β := C₀' * ε) hP1 hd hdm hJ2d hm2J hθ0.le hθ1 hwin hexp
  -- the numerical facts
  have h105 : (10 : ℝ) ^ m ≤ 5 ^ J := by
    calc (10 : ℝ) ^ m ≤ 25 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = 5 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ 5 ^ J := pow_le_pow_right₀ (by norm_num) hm2J
  have he1 : Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4)) ≤
      Real.exp (3 * θ ^ 2 / 4) * Real.exp (-(c₁ * L / A ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hfl : ((m - d + 1 : ℕ) : ℝ) / d - 1 < ((m - d + 1) / d : ℕ) := by
      have := Nat.lt_div_mul_add (a := m - d + 1) (show 0 < d by omega)
      have h' : ((m - d + 1 : ℕ) : ℝ) < ((m - d + 1) / d : ℕ) * d + d := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith
    have hcast : ((m - d + 1 : ℕ) : ℝ) = m - d + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hdm]; simp
    rw [hcast] at hfl
    have hc₁le : c₁ ≤ θ ^ 2 * c₂ / (4 * d) := min_le_left _ _
    have hLA0 : 0 ≤ L / A ^ 2 := by positivity
    have key : θ ^ 2 * c₂ / (4 * d) * (L / A ^ 2) - 3 * θ ^ 2 / 4 ≤
        θ ^ 2 * ((m - d + 1) / d : ℕ) / 4 := by
      have h1 : c₂ * L / A ^ 2 - 1 ≤ m := by linarith
      have h2 : ((m : ℝ) - d + 1) / d - 1 ≥ (c₂ * L / A ^ 2 - 1) / d - 2 := by
        rw [ge_iff_le]
        have e : ((m : ℝ) - d + 1) / d = m / d - 1 + 1 / d := by field_simp
        rw [e]
        have : (c₂ * L / A ^ 2 - 1) / d ≤ m / d := div_le_div_of_nonneg_right h1 (by positivity)
        have : (0 : ℝ) ≤ 1 / d := by positivity
        linarith
      have h3 : (c₂ * L / A ^ 2 - 1) / d - 2 ≥ c₂ * (L / A ^ 2) / d - 3 := by
        have e : (c₂ * L / A ^ 2 - 1) / d = c₂ * (L / A ^ 2) / d - 1 / d := by field_simp
        rw [e]
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hdr
        linarith
      have h4 : c₂ * (L / A ^ 2) / d - 3 < ((m - d + 1) / d : ℕ) := by linarith
      have e2 : θ ^ 2 * c₂ / (4 * d) * (L / A ^ 2) = θ ^ 2 * (c₂ * (L / A ^ 2) / d) / 4 := by
        field_simp
      rw [e2]
      nlinarith [sq_nonneg θ]
    have : c₁ * L / A ^ 2 ≤ θ ^ 2 * c₂ / (4 * d) * (L / A ^ 2) := by
      rw [show c₁ * L / A ^ 2 = c₁ * (L / A ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hc₁le hLA0
    linarith
  have hfive : (1 / 5 : ℝ) ^ (J / 2) ≤ ε := by
    rw [hε, show (1 / 5 : ℝ) ^ (J / 2) = Real.exp (-((J / 2 : ℕ) * Real.log 5)) by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5), one_div,
        inv_pow]]
    apply Real.exp_le_exp.2
    have h5 := log_five_ge_one
    have hJ2 : (A * L) / 4 ≤ ((J / 2 : ℕ) : ℝ) := by
      have h1 := Nat.lt_div_mul_add (a := J) (show 0 < 2 by norm_num)
      have h1' : (J : ℝ) < ((J / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast h1
      linarith
    have hc₀A : c₀ * L / A ^ 2 ≤ A * L / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 4 * c₀ ≤ A ^ 3 := by linarith
      have hL0 : 0 ≤ L := by linarith
      nlinarith
    have : c₀ * L / A ^ 2 ≤ ((J / 2 : ℕ) : ℝ) * Real.log 5 := by
      have h0 : (0 : ℝ) ≤ ((J / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have h10e : (10 : ℝ) ^ m * ε ≤ Real.exp (-(c₁ * L / A ^ 2)) := by
    rw [hε, show (10 : ℝ) ^ m = Real.exp (m * Real.log 10) by
      rw [← Real.exp_log (show (0 : ℝ) < 10 by norm_num), ← Real.exp_nat_mul]; simp,
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hc₁le : c₁ ≤ 3 * c₀ / 4 := min_le_right _ _
    have h1 : (m : ℝ) * Real.log 10 ≤ c₀ * L / A ^ 2 / 4 := by
      have : (m : ℝ) * Real.log 10 ≤ c₂ * L / A ^ 2 * Real.log 10 :=
        mul_le_mul_of_nonneg_right hmle hlog10.le
      rw [hc₂] at this
      have e : c₀ / (4 * Real.log 10) * L / A ^ 2 * Real.log 10 = c₀ * L / A ^ 2 / 4 := by
        field_simp
      linarith
    have h2 : c₁ * L / A ^ 2 ≤ 3 * c₀ / 4 * L / A ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hc₁le (by linarith)
    have e : 3 * c₀ / 4 * L / A ^ 2 = c₀ * L / A ^ 2 - c₀ * L / A ^ 2 / 4 := by ring
    linarith
  have hq : J / m ≤ J := Nat.div_le_self J m
  have hsimp := explicit_simplify (d := d) (m := m) (J := J) (q := J / m) (M := M) (θ := θ)
    (c₀ := c₀) (c₁ := c₁) (C₀' := C₀') (L := L) (A := A) hd hJ1 hq hC₀'0 h105 he1 hfive h10e
  -- the class size
  have hCcl0 : (0 : ℝ) ≤ Ccl := Nat.cast_nonneg _
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  -- `|C| ≥ X/(2P)`
  have hCbig : (X : ℝ) / (2 * P) ≤ Ccl := by
    obtain ⟨n₀', M', _, _, hMl', hmem', _⟩ := class_param (N₀ := N₀) (X := X) (a := a)
      (B₀ := 8 * J) hP1
    have hsub : (range M').image (fun h => n₀' + P * h) ⊆
        (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) := by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hn
      exact hmem' h (Finset.mem_range.1 hh)
    have hinj : Set.InjOn (fun h => n₀' + P * h) ↑(range M') := by
      intro h _ h' _ hhh
      simp only at hhh
      have : P * h = P * h' := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    have hc' : (M' : ℝ) ≤ Ccl := by exact_mod_cast hc
    have : (X : ℝ) / (2 * P) ≤ X / P - (8 * J : ℕ) / P - 1 := by
      push_cast
      rw [show (X : ℝ) / P - 8 * J / P - 1 = (X - 8 * J - P) / P by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at hMl' this
    linarith
  have hJeC : 2 ≤ e' * Ccl := by
    have h1 : (X : ℝ) / (2 * P) ≥ (X : ℝ) ^ (1 - κ) / 8 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      have e : (X : ℝ) = (X : ℝ) ^ (1 - κ) * (X : ℝ) ^ κ := by
        rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
      have : 0 ≤ (X : ℝ) ^ (1 - κ) := by positivity
      nlinarith
    have h2 : (X : ℝ) ^ (-((1 - κ) / 2)) * ((X : ℝ) ^ (1 - κ) / 8) = (X : ℝ) ^ ((1 - κ) / 2) / 8 := by
      rw [mul_div_assoc', ← Real.rpow_add hXpos]
      congr 2; ring
    have h3 : (X : ℝ) ^ (-((1 - κ) / 2)) * ((X : ℝ) ^ (1 - κ) / 8) ≤ e' * Ccl := by
      apply mul_le_mul he'X (h1.le.trans hCbig) (by positivity) he'0.le
    rw [h2] at h3
    linarith
  have hsmallterm : ((8 * J : ℕ) : ℝ) / P + 1 ≤ 20 * J * e' * Ccl := by
    have h1 : ((8 * J : ℕ) : ℝ) / P ≤ 16 * J * Ccl / X := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hXpos]
      have := hCbig
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have h2 : 16 * J * Ccl / X ≤ 16 * J * e' * Ccl := by
      have hXinv : 1 / (X : ℝ) ≤ e' := by
        have : (X : ℝ) ^ (-(1 : ℝ)) ≤ (X : ℝ) ^ (-((1 - κ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg_one] at this
        rw [one_div]
        linarith
      calc (16 : ℝ) * J * Ccl / X = 16 * J * Ccl * (1 / X) := by ring
        _ ≤ 16 * J * Ccl * e' := mul_le_mul_of_nonneg_left hXinv (by positivity)
        _ = 16 * J * e' * Ccl := by ring
    have h3 : (1 : ℝ) ≤ J * e' * Ccl := by nlinarith
    linarith
  -- the final case analysis
  have hE : Real.exp (-(c₁ * L / A ^ 2)) = e' ^ 2 := by
    rw [he', ← Real.exp_nat_mul]; congr 1; rw [hc]; push_cast; ring
  rw [hE] at hsimp
  have hbad' : (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
      ¬ GoodWindow d δ J (2 ^ n))).card : ℝ) ≤ 20 * J * e' * Ccl + K * (J : ℝ) ^ 2 * e' ^ 2 * Ccl := by
    have hMC' : (M : ℝ) ≤ Ccl := hMC
    have : K * (J : ℝ) ^ 2 * e' ^ 2 * M ≤ K * (J : ℝ) ^ 2 * e' ^ 2 * Ccl :=
      mul_le_mul_of_nonneg_left hMC' (by positivity)
    linarith
  exact final_case hbadC hbad' hCcl0 hJr he'0 hK0 (by rw [hCfin]; linarith)

end ZeroFreePowers
