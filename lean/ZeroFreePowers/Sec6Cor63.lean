import ZeroFreePowers.Sec6Thm61
import ZeroFreePowers.Prop210

/-!
# Corollary 6.3 (powers with few zeros in a class), from Lemma 6.4

`cor_6_3`: there is `c_κ > 0` such that for every `B ≥ 0` the number of exponents in a class
modulo `P_k` (inside an interval of `X` exponents) for which `2^n` has at most `B log₅ X`
decimal zeros is `O_{κ,B}(X^(-c_κ/(1+B)²))` times the size of the class. The proof applies
Theorem 6.1 to the digit zero with tolerance `1/20` and `A = A₀ + 25 (B + 1)`.
-/

namespace ZeroFreePowers

open Finset

/-- A good window for the digit zero gives many zeros. -/
lemma zeroCount_of_goodWindow {J x : ℕ} (hJ : 1 ≤ J) (h : GoodWindow 1 (1 / 20) J x) :
    (J : ℝ) / 20 ≤ zeroCount x := by
  obtain ⟨hx, hw⟩ := h
  have h0 := hw 0 (by norm_num)
  have hJJ : (J - 1 + 1 : ℕ) = J := by omega
  rw [hJJ] at h0
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hcount : (J : ℝ) / 20 ≤ wordCount 1 0 x J := by
    have := (abs_le.1 h0).1
    have h' : 1 / 20 ≤ (wordCount 1 0 x J : ℝ) / J := by norm_num at this ⊢; linarith
    rw [le_div_iff₀ hJr] at h'
    linarith
  have hsub : wordCount 1 0 x J ≤ ((range (2 * J)).filter (fun e => digit x e = 0)).card := by
    unfold wordCount
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    refine ⟨by omega, ?_⟩
    unfold digit
    simpa using hp.2
  have hz := zeros_below_le hx
  have : (wordCount 1 0 x J : ℝ) ≤ zeroCount x := by exact_mod_cast hsub.trans hz
  linarith

lemma exp_eq_rpow {X : ℕ} (hX : 1 ≤ X) (c A : ℝ) :
    Real.exp (-(c * L5 X / A ^ 2)) = (X : ℝ) ^ (-(c / (A ^ 2 * Real.log 5))) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.rpow_def_of_pos hXpos]
  congr 1
  unfold L5 Real.logb
  have h5 : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  by_cases hA : A = 0
  · subst hA; simp
  field_simp

/-- **Corollary 6.3**, from Lemma 6.4. -/
theorem cor_6_3 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) :
    ∃ cκ : ℝ, 0 < cκ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
          (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X)).card : ℝ) ≤
        C * (X : ℝ) ^ (-(cκ / (1 + B) ^ 2)) *
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨A₀, c, C, hc, X₀, h61⟩ := thm_6_1 hκ0 hκ1 h64 (d := 1) le_rfl (δ := 1 / 20)
    (by norm_num) (by norm_num)
  set A₁ := max A₀ 1 with hA₁
  have hA₁1 : 1 ≤ A₁ := le_max_right _ _
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set cκ := c / (2 * (A₁ + 25) ^ 2 * Real.log 5) with hcκ
  have hcκ0 : 0 < cκ := by positivity
  refine ⟨cκ, hcκ0, fun B hB => ?_⟩
  set A := A₁ + 25 * (B + 1) with hA
  set t := cκ / (1 + B) ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have hAge : A₀ ≤ A := by rw [hA]; linarith [le_max_left A₀ 1]
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hAle : A ≤ (A₁ + 25) * (1 + B) := by rw [hA]; nlinarith
  refine ⟨max C 0 * A / t, max X₀ ⌈(5 : ℝ) ^ (A ^ 2 + 1)⌉₊, fun X hX N₀ a => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ (A ^ 2 + 1) ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hXge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := le_trans (Real.one_le_rpow (by norm_num) (by positivity)) hX5
    exact_mod_cast this
  have hL : A ^ 2 + 1 ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hAL : A ≤ Real.sqrt (L5 X) := by
    rw [show A = Real.sqrt (A ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmain := h61 X hX0 A hAge hAL N₀ a
  set P := period (kOf κ X) with hP
  set J := JOf A X with hJ
  set L := L5 X with hLdef
  have hL1 : 1 ≤ L := by nlinarith
  have hJ1 : 1 ≤ J := by
    have : A * L - 1 < J := Nat.sub_one_lt_floor _
    have : (1 : ℝ) ≤ J := by nlinarith
    exact_mod_cast this
  have hJle : (J : ℝ) ≤ A * L := Nat.floor_le (by positivity)
  -- few zeros means a bad window
  have hsub : (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
      (zeroCount (2 ^ n) : ℝ) ≤ B * L) ⊆
      (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ¬ GoodWindow 1 (1 / 20) J (2 ^ n)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, hn.2.1, fun hg => ?_⟩
    have hz := zeroCount_of_goodWindow hJ1 hg
    have : A * L - 1 < J := Nat.sub_one_lt_floor _
    have h25 : 25 * (B + 1) ≤ A := by rw [hA]; linarith
    nlinarith [hn.2.2]
  have hc1 : (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
      (zeroCount (2 ^ n) : ℝ) ≤ B * L)).card : ℝ) ≤
      (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
        ¬ GoodWindow 1 (1 / 20) J (2 ^ n))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hc1.trans (hmain.trans ?_)
  set Ccl := (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card : ℝ) with hCcl
  have hCcl0 : 0 ≤ Ccl := Nat.cast_nonneg _
  -- the exponent
  have hexp : Real.exp (-(c * L / A ^ 2)) ≤ (X : ℝ) ^ (-(2 * t)) := by
    rw [hLdef, exp_eq_rpow hXge1]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hXge1)
    rw [neg_le_neg_iff, ht, hcκ]
    have hA2 : A ^ 2 ≤ (A₁ + 25) ^ 2 * (1 + B) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hAle 2
    have e : 2 * (c / (2 * (A₁ + 25) ^ 2 * Real.log 5) / (1 + B) ^ 2) =
        c / ((A₁ + 25) ^ 2 * (1 + B) ^ 2 * Real.log 5) := by field_simp
    rw [e]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact mul_le_mul_of_nonneg_right hA2 hlog5.le
  -- the logarithm
  have hLt : L * (X : ℝ) ^ (-(2 * t)) ≤ (1 / t) * (X : ℝ) ^ (-t) := by
    have h1 := logb_le_rpow_div (X := (X : ℝ)) hXpos.le ht0
    have h2 : (X : ℝ) ^ t * (X : ℝ) ^ (-(2 * t)) = (X : ℝ) ^ (-t) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    calc L * (X : ℝ) ^ (-(2 * t)) ≤ (X : ℝ) ^ t / t * (X : ℝ) ^ (-(2 * t)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / t) * ((X : ℝ) ^ t * (X : ℝ) ^ (-(2 * t))) := by ring
      _ = (1 / t) * (X : ℝ) ^ (-t) := by rw [h2]
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hCm0 : 0 ≤ max C 0 := le_max_right _ _
  calc C * J * Real.exp (-(c * L / A ^ 2)) * Ccl
      ≤ max C 0 * (A * L) * (X : ℝ) ^ (-(2 * t)) * Ccl := by
        apply mul_le_mul_of_nonneg_right _ hCcl0
        apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
        calc C * (J : ℝ) ≤ max C 0 * J := mul_le_mul_of_nonneg_right hCm (Nat.cast_nonneg _)
          _ ≤ max C 0 * (A * L) := mul_le_mul_of_nonneg_left hJle hCm0
    _ = max C 0 * A * (L * (X : ℝ) ^ (-(2 * t))) * Ccl := by ring
    _ ≤ max C 0 * A * ((1 / t) * (X : ℝ) ^ (-t)) * Ccl := by
        apply mul_le_mul_of_nonneg_right _ hCcl0
        exact mul_le_mul_of_nonneg_left hLt (by positivity)
    _ = max C 0 * A / t * (X : ℝ) ^ (-t) * Ccl := by ring

/-- **Corollary 6.3** for any union of classes. -/
theorem cor_6_3_union {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) :
    ∃ cκ : ℝ, 0 < cκ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ : ℕ,
      ∀ S : Finset ℕ,
      (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) ∈ S ∧
          (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X)).card : ℝ) ≤
        C * (X : ℝ) ^ (-(cκ / (1 + B) ^ 2)) *
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) ∈ S)).card := by
  classical
  obtain ⟨cκ, hcκ, h⟩ := cor_6_3 hκ0 hκ1 h64
  refine ⟨cκ, hcκ, fun B hB => ?_⟩
  obtain ⟨C, X₀, hC⟩ := h B hB
  refine ⟨max C 0, X₀, fun X hX N₀ S => ?_⟩
  set P := period (kOf κ X) with hP
  have hP0 : 0 < P := period_pos _
  set w := (X : ℝ) ^ (-(cκ / (1 + B) ^ 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hfib1 := Finset.card_eq_sum_card_fiberwise (f := fun n => n % P) (t := S)
    (s := (Ico N₀ (N₀ + X)).filter (fun n => n % P ∈ S ∧ (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X))
    (fun n hn => (Finset.mem_filter.1 hn).2.1)
  have hfib2 := Finset.card_eq_sum_card_fiberwise (f := fun n => n % P) (t := S)
    (s := (Ico N₀ (N₀ + X)).filter (fun n => n % P ∈ S)) (fun n hn => (Finset.mem_filter.1 hn).2)
  rw [hfib1, hfib2]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have e1 : ((Ico N₀ (N₀ + X)).filter (fun n => n % P ∈ S ∧
      (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X)).filter (fun n => n % P = r) =
      (Ico N₀ (N₀ + X)).filter (fun n => n % P = r % P ∧ (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X) ∨
      r ≥ P := by
    rcases lt_or_ge r P with hrP | hrP
    · left
      ext n
      simp only [Finset.mem_filter, Nat.mod_eq_of_lt hrP]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
      · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, h4 ▸ hr, h3⟩, h4⟩
    · right; exact hrP
  have e2 : ((Ico N₀ (N₀ + X)).filter (fun n => n % P ∈ S)).filter (fun n => n % P = r) =
      (Ico N₀ (N₀ + X)).filter (fun n => n % P = r % P) ∨ r ≥ P := by
    rcases lt_or_ge r P with hrP | hrP
    · left
      ext n
      simp only [Finset.mem_filter, Nat.mod_eq_of_lt hrP]
      constructor
      · rintro ⟨⟨h1, _⟩, h4⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h4⟩; exact ⟨⟨h1, h4 ▸ hr⟩, h4⟩
    · right; exact hrP
  rcases lt_or_ge r P with hrP | hrP
  · rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · rw [e1, e2]
        have := hC X hX N₀ r
        have hc0 : (0 : ℝ) ≤ ((Ico N₀ (N₀ + X)).filter (fun n => n % P = r % P)).card :=
          Nat.cast_nonneg _
        calc _ ≤ C * w * ((Ico N₀ (N₀ + X)).filter (fun n => n % P = r % P)).card := this
          _ ≤ max C 0 * w * ((Ico N₀ (N₀ + X)).filter (fun n => n % P = r % P)).card := by
              apply mul_le_mul_of_nonneg_right _ hc0
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
          _ = _ := by ring
      · omega
    · omega
  · have hz : ((Ico N₀ (N₀ + X)).filter (fun n => n % P ∈ S ∧
        (zeroCount (2 ^ n) : ℝ) ≤ B * L5 X)).filter (fun n => n % P = r) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      have := Nat.mod_lt n hP0
      omega
    rw [hz]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end ZeroFreePowers
