import ZeroFreePowers.RealSets
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Section 7: the example with no adjacent binary ones (conditional)

Let `K` be the set of `t ∈ [0, 1)` with no two adjacent ones in binary (digits `⌊t 2^i⌋ mod 2`,
the terminating convention). The paper bounds `dim_H(F ∩ K) ≤ d₂ + log₁₀ 9 - 1` and
`dim_H(G ∩ K) ≤ d₂ + log₁₀ b - 1`, `d₂ = log₂ φ`, with the integer intersection theorem of
Glasscock, Moreira and Richter [GMR, Theorem B]. That theorem is not in Mathlib. `GMRBound` states
it in the form the paper uses; the two results below assume it, and everything else is proved:
the closure of the three integer sets under deleting outer digits, their mass dimensions, and the
covering argument.
-/

namespace ZeroFreePowers

open Finset

/-! ### The hypothesis -/

/-- `A` is closed under deleting the last or the leading base-`b` digit. -/
def ClosedOuter (b : ℕ) (A : Set ℕ) : Prop :=
  ∀ v ∈ A, v / b ∈ A ∧ v % b ^ Nat.log b v ∈ A

open scoped Classical in
/-- Upper mass dimension at most `d`: at most `C_ε Y^(d + ε)` elements of `A` lie below `Y`. -/
def MassDimLE (A : Set ℕ) (d : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    (((range Y).filter (· ∈ A)).card : ℝ) ≤ C * (Y : ℝ) ^ (d + ε)

/-- The integer intersection theorem of Glasscock, Moreira and Richter [GMR, Theorem B], in the
form used in the paper: for `A` closed under deleting outer binary digits and `B` closed under
deleting outer decimal digits, the upper mass dimension of `A ∩ B` is at most
`max(0, dim A + dim B - 1)`. -/
def GMRBound : Prop :=
  ∀ (A B : Set ℕ) (d₂ d₁₀ : ℝ), ClosedOuter 2 A → ClosedOuter 10 B → MassDimLE A d₂ →
    MassDimLE B d₁₀ → MassDimLE (A ∩ B) (max 0 (d₂ + d₁₀ - 1))

/-! ### Binary integers without adjacent ones -/

/-- No two adjacent ones in the binary expansion of `v`. -/
def NoAdjOnes (v : ℕ) : Prop := ∀ j, ¬ (v / 2 ^ j % 2 = 1 ∧ v / 2 ^ (j + 1) % 2 = 1)

noncomputable instance : DecidablePred NoAdjOnes := Classical.decPred _

/-- `K`: the `t ∈ [0, 1)` with no two adjacent ones among the binary digits `⌊t 2^i⌋ mod 2`. -/
def setK : Set ℝ :=
  {t | 0 ≤ t ∧ t < 1 ∧ ∀ i ≥ 1, ¬ (⌊t * 2 ^ i⌋₊ % 2 = 1 ∧ ⌊t * 2 ^ (i + 1)⌋₊ % 2 = 1)}

lemma floor_div_two_pow {x : ℝ} {i j : ℕ} (hij : i ≤ j) :
    ⌊x * 2 ^ j⌋₊ / 2 ^ i = ⌊x * 2 ^ (j - i)⌋₊ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, ← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

lemma noAdjOnes_vn {t : ℝ} (ht : t ∈ setK) (n : ℕ) : NoAdjOnes (vn t n) := by
  obtain ⟨ht0, ht1, hK⟩ := ht
  rintro j ⟨h1, h2⟩
  unfold vn at h1 h2
  rcases lt_or_ge (j + 1) n with hj | hj
  · rw [floor_div_two_pow (by omega)] at h1 h2
    exact hK (n - (j + 1)) (by omega) ⟨h2, by rw [show n - (j + 1) + 1 = n - j by omega]; exact h1⟩
  · have hlt : ⌊t * 2 ^ n⌋₊ < 2 ^ (j + 1) := by
      have : ⌊t * 2 ^ n⌋₊ < 2 ^ n := (Nat.floor_lt (by positivity)).2 (by
        push_cast
        have : (0 : ℝ) < 2 ^ n := by positivity
        nlinarith)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hj)
    rw [Nat.div_eq_of_lt hlt] at h2
    simp at h2

lemma bit_mod_pow {v k j : ℕ} (hj : j < k) : v % 2 ^ k / 2 ^ j % 2 = v / 2 ^ j % 2 := by
  rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hj.le],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

lemma closedOuter_noAdjOnes : ClosedOuter 2 {v | NoAdjOnes v} := by
  intro v hv
  refine ⟨fun j ⟨h1, h2⟩ => hv (j + 1) ⟨?_, ?_⟩, fun j ⟨h1, h2⟩ => ?_⟩
  · rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
  · rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h2
  · set k := Nat.log 2 v
    rcases lt_or_ge (j + 1) k with hj | hj
    · rw [bit_mod_pow (by omega)] at h1
      rw [bit_mod_pow hj] at h2
      exact hv j ⟨h1, h2⟩
    · have hlt : v % 2 ^ k < 2 ^ (j + 1) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hj)
      rw [Nat.div_eq_of_lt hlt] at h2
      simp at h2

/-- The weight `φ⁻¹` on odd integers, `1` on even ones. -/
noncomputable def bwt (v : ℕ) : ℝ := if v % 2 = 1 then Real.goldenRatio⁻¹ else 1

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ x ∈ range (2 * N), f x = ∑ v ∈ range N, (f (2 * v) + f (2 * v + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

lemma noAdjOnes_two_mul_add {v b : ℕ} (hb : b ≤ 1) :
    NoAdjOnes (2 * v + b) ↔ NoAdjOnes v ∧ ¬ (b = 1 ∧ v % 2 = 1) := by
  have hdiv : ∀ j, (2 * v + b) / 2 ^ (j + 1) = v / 2 ^ j := fun j => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      show (2 * v + b) / 2 = v by omega]
  constructor
  · intro h
    refine ⟨fun j hj => h (j + 1) ?_, fun ⟨hb1, hv⟩ => h 0 ⟨?_, ?_⟩⟩
    · rw [hdiv, hdiv]; exact hj
    · simp only [pow_zero, Nat.div_one]; omega
    · rw [hdiv]; simpa using hv
  · rintro ⟨h, h'⟩ j ⟨h1, h2⟩
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one, zero_add] at h1 h2
      rw [show 2 ^ 1 = 2 by norm_num, show (2 * v + b) / 2 = v by omega] at h2
      exact h' ⟨by omega, h2⟩
    | succ j =>
      rw [hdiv] at h1 h2
      exact h j ⟨h1, h2⟩

lemma sum_bwt (n : ℕ) :
    ∑ v ∈ (range (2 ^ n)).filter NoAdjOnes, bwt v = Real.goldenRatio ^ n := by
  have hφ := Real.goldenRatio_sq
  have hφ0 := Real.goldenRatio_pos
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show range 1 = {0} by rfl, Finset.filter_singleton,
      if_pos (by intro j ⟨h1, _⟩; simp at h1)]
    simp [bwt]
  | succ n ih =>
    rw [Finset.sum_filter, pow_succ', sum_range_two_mul, pow_succ, ← ih, Finset.sum_filter,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h0 := noAdjOnes_two_mul_add (v := v) (b := 0) (by norm_num)
    have h1 := noAdjOnes_two_mul_add (v := v) (b := 1) (by norm_num)
    rw [add_zero] at h0
    have hb0 : bwt (2 * v) = 1 := by unfold bwt; rw [if_neg (by omega)]
    have hb1 : bwt (2 * v + 1) = Real.goldenRatio⁻¹ := by unfold bwt; rw [if_pos (by omega)]
    by_cases hv : NoAdjOnes v
    · rw [if_pos (h0.2 ⟨hv, by omega⟩), if_pos hv, hb0]
      by_cases hodd : v % 2 = 1
      · rw [if_neg (fun h => (h1.1 h).2 ⟨rfl, hodd⟩)]
        unfold bwt
        rw [if_pos hodd, inv_mul_cancel₀ hφ0.ne']
        ring
      · rw [if_pos (h1.2 ⟨hv, fun h => hodd h.2⟩), hb1]
        unfold bwt
        rw [if_neg hodd, hinv]
        ring
    · rw [if_neg (fun h => hv (h0.1 h).1), if_neg (fun h => hv (h1.1 h).1), if_neg hv]
      simp

lemma card_noAdjOnes_le (n : ℕ) :
    (((range (2 ^ n)).filter NoAdjOnes).card : ℝ) ≤ Real.goldenRatio ^ (n + 1) := by
  have hφ0 := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hle : ∀ v, Real.goldenRatio⁻¹ ≤ bwt v := fun v => by
    unfold bwt
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ hφ1.le
  have h : (((range (2 ^ n)).filter NoAdjOnes).card : ℝ) * Real.goldenRatio⁻¹ ≤
      Real.goldenRatio ^ n := by
    rw [← sum_bwt n, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => by simpa using hle v
  rw [pow_succ]
  rw [← div_eq_mul_inv, div_le_iff₀ hφ0] at h
  exact h

lemma card_filter_mem_setOf (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    haveI := Classical.decPred (· ∈ {v | p v})
    (s.filter (· ∈ {v | p v})).card = (s.filter p).card := by
  congr 1
  ext v
  simp only [Finset.mem_filter, Set.mem_ofPred_eq]

open scoped Classical in
lemma massDimLE_noAdjOnes : MassDimLE {v | NoAdjOnes v} (Real.logb 2 Real.goldenRatio) := by
  intro ε hε
  have hφ0 := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  refine ⟨Real.goldenRatio ^ 2, fun Y hY => ?_⟩
  set n := Nat.log 2 Y
  have hY1 : Y < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y
  have hY2 : 2 ^ n ≤ Y := Nat.pow_log_le_self 2 (by omega)
  have hcard : (((range Y).filter (· ∈ {v | NoAdjOnes v})).card : ℝ) ≤
      Real.goldenRatio ^ (n + 2) := by
    have hsub : (range Y).filter (· ∈ {v | NoAdjOnes v}) ⊆ (range (2 ^ (n + 1))).filter NoAdjOnes := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by omega, hv.2⟩
    calc _ ≤ (((range (2 ^ (n + 1))).filter NoAdjOnes).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Real.goldenRatio ^ (n + 1 + 1) := card_noAdjOnes_le (n + 1)
  have hpow : Real.goldenRatio ^ n ≤ (Y : ℝ) ^ (Real.logb 2 Real.goldenRatio) := by
    have h1 : ((2 : ℝ) ^ n) ^ (Real.logb 2 Real.goldenRatio) ≤
        (Y : ℝ) ^ (Real.logb 2 Real.goldenRatio) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY2)
        (Real.logb_nonneg (by norm_num) hφ1.le)
    refine le_trans (le_of_eq ?_) h1
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hφ0,
      Real.rpow_natCast]
  have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hmono : (Y : ℝ) ^ (Real.logb 2 Real.goldenRatio) ≤
      (Y : ℝ) ^ (Real.logb 2 Real.goldenRatio + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1r (by linarith)
  calc _ ≤ Real.goldenRatio ^ (n + 2) := hcard
    _ = Real.goldenRatio ^ 2 * Real.goldenRatio ^ n := by ring
    _ ≤ Real.goldenRatio ^ 2 * (Y : ℝ) ^ (Real.logb 2 Real.goldenRatio + ε) :=
        mul_le_mul_of_nonneg_left (hpow.trans hmono) (by positivity)

/-! ### The decimal sets -/

lemma noZeroDigit_of_zeroFreeWord {j x : ℕ} (h : ZeroFreeWord j x) : NoZeroDigit x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : x = 0 := by have := h.1; simpa using this
    subst this
    simp [NoZeroDigit]
  · have hd := h.2 (j - 1) (by omega)
    have hlow : 10 ^ (j - 1) ≤ x := by
      by_contra hlt
      push Not at hlt
      apply hd
      unfold digit
      rw [Nat.div_eq_of_lt hlt]
    have hne : x ≠ 0 := by have := Nat.one_le_pow (j - 1) 10 (by norm_num); omega
    rw [noZeroDigit_iff]
    have hlen : (Nat.digits 10 x).length = j := by
      rw [Nat.length_digits 10 x (by norm_num) hne,
        Nat.log_eq_of_pow_le_of_lt_pow hlow (by rw [Nat.sub_add_cancel hj]; exact h.1)]
      omega
    rw [hlen]
    exact h

lemma noZeroDigit_div_ten {v : ℕ} (hv : NoZeroDigit v) : NoZeroDigit (v / 10) := by
  rw [noZeroDigit_iff] at hv
  set n := (Nat.digits 10 v).length
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have : v = 0 := by have := hv.1; rw [h0] at this; simpa using this
    subst this
    simp [NoZeroDigit]
  · have hw := hv.window (i := 1) (w := n - 1) (by omega)
    have hlt : v / 10 ^ 1 < 10 ^ (n - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add, Nat.sub_add_cancel hn]
      exact hv.1
    rw [Nat.mod_eq_of_lt hlt, pow_one] at hw
    exact noZeroDigit_of_zeroFreeWord hw

lemma noZeroDigit_mod_log {v : ℕ} (hv : NoZeroDigit v) : NoZeroDigit (v % 10 ^ Nat.log 10 v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · simp [NoZeroDigit]
  rw [noZeroDigit_iff] at hv
  have hlen : (Nat.digits 10 v).length = Nat.log 10 v + 1 :=
    Nat.length_digits 10 v (by norm_num) (by omega)
  rw [hlen] at hv
  have hw := hv.window (i := 0) (w := Nat.log 10 v) (by omega)
  rw [pow_zero, Nat.div_one] at hw
  exact noZeroDigit_of_zeroFreeWord hw

lemma noPair_div_ten {v : ℕ} (hv : NoPair v) : NoPair (v / 10) := by
  intro i h
  rw [← digit_succ] at h
  rw [← digit_succ]
  exact hv (i + 1) h

lemma digit_mod_pow_of_le {v k i : ℕ} (hi : k ≤ i) : digit (v % 10 ^ k) i = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) hi))]

lemma noPair_mod_pow {v : ℕ} (hv : NoPair v) (k : ℕ) : NoPair (v % 10 ^ k) := by
  intro i h
  rcases lt_or_ge (i + 1) k with hk | hk
  · rw [digit_mod_pow hk] at h
    rw [digit_mod_pow (by omega : i < k)]
    exact hv i h
  · rw [digit_mod_pow_of_le hk] at h
    omega

lemma closedOuter_noZeroDigit : ClosedOuter 10 {v | NoZeroDigit v} := fun _ hv =>
  ⟨noZeroDigit_div_ten hv, noZeroDigit_mod_log hv⟩

lemma closedOuter_pairFree : ClosedOuter 10 {v | NoZeroDigit v ∧ NoPair v} := fun _ hv =>
  ⟨⟨noZeroDigit_div_ten hv.1, noPair_div_ten hv.2⟩,
    ⟨noZeroDigit_mod_log hv.1, noPair_mod_pow hv.2 _⟩⟩

open scoped Classical in
lemma massDimLE_of_le {A : Set ℕ} {d C : ℝ}
    (h : ∀ X : ℕ, 1 ≤ X → (((range (X + 1)).filter (· ∈ A)).card : ℝ) ≤ C * (X : ℝ) ^ d) :
    MassDimLE A d := by
  intro ε hε
  refine ⟨C, fun Y hY => ?_⟩
  have hsub : (range Y).filter (· ∈ A) ⊆ (range (Y + 1)).filter (· ∈ A) :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
  have h1 := h Y hY
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hC : 0 ≤ C := by
    have h0 := h 1 le_rfl
    have : (0 : ℝ) ≤ (((range (1 + 1)).filter (· ∈ A)).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h0
    linarith
  calc (((range Y).filter (· ∈ A)).card : ℝ) ≤ (((range (Y + 1)).filter (· ∈ A)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * (Y : ℝ) ^ d := h1
    _ ≤ C * (Y : ℝ) ^ (d + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) hC

open scoped Classical in
lemma massDimLE_noZeroDigit : MassDimLE {v | NoZeroDigit v} (Real.logb 10 9) := by
  refine massDimLE_of_le (C := 81) fun X hX => ?_
  rw [card_filter_mem_setOf]
  exact card_zeroFree_le hX

lemma card_pairFree_pow_le (L : ℕ) :
    (((range (10 ^ L)).filter fun v => NoZeroDigit v ∧ NoPair v).card : ℝ) ≤
      bG / ((bG - 1) * (bG - 8)) * bG ^ L := by
  have hb := bG_gt
  have hsub : (range (10 ^ L)).filter (fun v => NoZeroDigit v ∧ NoPair v) ⊆
      (range (L + 1)).biUnion fun m => (zfw m).filter NoPair := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.mem_biUnion]
    refine ⟨(Nat.digits 10 v).length, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := (Nat.digits_length_le_iff (by norm_num) v).2 hv.1
      omega
    · rw [Finset.mem_filter, mem_zfw]
      exact ⟨(noZeroDigit_iff v).1 hv.2.1, hv.2.2⟩
  calc (((range (10 ^ L)).filter fun v => NoZeroDigit v ∧ NoPair v).card : ℝ)
      ≤ (((range (L + 1)).biUnion fun m => (zfw m).filter NoPair).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ m ∈ range (L + 1), (((zfw m).filter NoPair).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ range (L + 1), bG ^ m / (bG - 8) :=
        Finset.sum_le_sum fun m _ => card_noPair_le m
    _ = (bG ^ (L + 1) - 1) / (bG - 1) / (bG - 8) := by
        rw [← Finset.sum_div, geom_sum_eq (by linarith)]
    _ ≤ bG ^ (L + 1) / (bG - 1) / (bG - 8) := by
        gcongr
        all_goals linarith
    _ = bG / ((bG - 1) * (bG - 8)) * bG ^ L := by
        rw [pow_succ]
        field_simp

open scoped Classical in
lemma massDimLE_pairFree : MassDimLE {v | NoZeroDigit v ∧ NoPair v} (Real.logb 10 bG) := by
  have hb := bG_gt
  refine massDimLE_of_le (C := bG / ((bG - 1) * (bG - 8)) * bG) fun X hX => ?_
  rw [card_filter_mem_setOf]
  exact card_filter_le_rpow (by linarith)
    (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) card_pairFree_pow_le hX

/-! ### The dimension bounds -/

lemma ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_right h]

open scoped Classical in
/-- The covering step: a mass-dimension bound for the integer prefixes bounds the dimension. -/
lemma dimH_le_of_massDim {S : Set ℝ} {A : Set ℕ} {d : ℝ} (hd : 0 ≤ d) (hA : MassDimLE A d)
    (hS : ∀ t ∈ S, 0 < t ∧ t ≤ 1 ∧ ∀ N, ∃ n ≥ N, vn t n ∈ A) :
    dimH S ≤ ENNReal.ofReal d := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨C, hC⟩ := hA ε hε'
  have hC0 : 0 ≤ C := by
    have h0 := hC 1 le_rfl
    have : (0 : ℝ) ≤ (((range 1).filter (· ∈ A)).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h0
    linarith
  have hdim : dimH S ≤ ENNReal.ofReal (d + ε) := by
    refine dimH_le_of_count (by linarith) (· ∈ A) (C := C * 2 ^ (d + ε)) (B := 1) le_rfl
      (fun t ht => by simpa using hS t ht) fun X hX => ?_
    have h1 := hC (X + 1) (by omega)
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    calc _ ≤ C * ((X + 1 : ℕ) : ℝ) ^ (d + ε) := h1
      _ ≤ C * (2 * (X : ℝ)) ^ (d + ε) := by
          gcongr
          push_cast
          linarith
      _ = C * 2 ^ (d + ε) * (X : ℝ) ^ (d + ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          ring
  calc dimH S ≤ ENNReal.ofReal (d + ε) := hdim
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal d + ε := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Section 7, assuming the Glasscock–Moreira–Richter bound:**
`dim_H(F ∩ K) ≤ log₂ φ + log₁₀ 9 - 1`. -/
theorem dimH_setF_inter_K_le (hGMR : GMRBound) :
    dimH (setF ∩ setK) ≤
      ENNReal.ofReal (Real.logb 2 Real.goldenRatio + Real.logb 10 9 - 1) := by
  rw [← ofReal_max_zero]
  refine dimH_le_of_massDim (le_max_left _ _)
    (hGMR _ _ _ _ closedOuter_noAdjOnes closedOuter_noZeroDigit massDimLE_noAdjOnes
      massDimLE_noZeroDigit) fun t ⟨hF, hK⟩ => ⟨hF.1, hK.2.1.le, fun N => ?_⟩
  obtain ⟨n, hn, hz⟩ := hF.2 N
  exact ⟨n, hn, noAdjOnes_vn hK n, hz⟩

/-- **Section 7, assuming the Glasscock–Moreira–Richter bound:**
`dim_H(G ∩ K) ≤ log₂ φ + log₁₀ b - 1`. -/
theorem dimH_setG_inter_K_le (hGMR : GMRBound) :
    dimH (setG ∩ setK) ≤
      ENNReal.ofReal (Real.logb 2 Real.goldenRatio + Real.logb 10 bG - 1) := by
  rw [← ofReal_max_zero]
  refine dimH_le_of_massDim (le_max_left _ _)
    (hGMR _ _ _ _ closedOuter_noAdjOnes closedOuter_pairFree massDimLE_noAdjOnes
      massDimLE_pairFree) fun t ⟨hG, hK⟩ => ⟨hG.1, hK.2.1.le, fun N => ?_⟩
  obtain ⟨n, hn, hz, hz'⟩ := hG.2 N
  refine ⟨n, hn, noAdjOnes_vn hK n, hz, ?_⟩
  rcases vn_succ hG.1.le n with h | h
  · exact noPair_of (e := 0) (by norm_num) (by simpa [h] using hz')
  · exact noPair_of (e := 1) (by norm_num) (by rw [← h]; exact hz')

end ZeroFreePowers
