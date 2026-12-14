import Mathlib

/-!
# Decimal words and zero-free words

A `j`-digit word is a natural number `x < 10 ^ j`, read with exactly `j` decimal digits
(padded with leading zeros). It is *zero-free* if all `j` of these digits are nonzero.
Positions are counted from `0` at the units digit.

The repunit `R_j = 11…1` (`j` ones) is the least zero-free `j`-digit word.
-/

namespace ZeroFreePowers

/-- The decimal digit of `x` at position `i`, counting from `0` at the units. -/
def digit (x i : ℕ) : ℕ := x / 10 ^ i % 10

/-- `ZeroFreeWord j x`: `x` is a `j`-digit word whose `j` digits, padded with leading
zeros, are all nonzero. -/
def ZeroFreeWord (j x : ℕ) : Prop := x < 10 ^ j ∧ ∀ i < j, digit x i ≠ 0

instance (j x : ℕ) : Decidable (ZeroFreeWord j x) :=
  inferInstanceAs (Decidable (x < 10 ^ j ∧ ∀ i < j, digit x i ≠ 0))

/-- The repunit `R_j`, the `j`-digit word `11…1`, with `R_0 = 0`. -/
def repunit : ℕ → ℕ
  | 0 => 0
  | j + 1 => 10 * repunit j + 1

/-! ### Digits -/

lemma digit_zero (x : ℕ) : digit x 0 = x % 10 := by simp [digit]

lemma digit_div_pow (x t i : ℕ) : digit (x / 10 ^ t) i = digit x (t + i) := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_add]

lemma digit_succ (x i : ℕ) : digit x (i + 1) = digit (x / 10) i := by
  have := digit_div_pow x 1 i
  rw [pow_one] at this
  rw [this, Nat.add_comm]

lemma digit_mod_pow {x w i : ℕ} (h : i < w) : digit (x % 10 ^ w) i = digit x i := by
  unfold digit
  have hw : 10 ^ w = 10 ^ i * 10 ^ (w - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hw, Nat.mod_mul_right_div_self]
  have hd : 10 ∣ 10 ^ (w - i) := dvd_pow_self 10 (by omega)
  exact Nat.mod_mod_of_dvd _ hd

lemma digit_lt (x i : ℕ) : digit x i < 10 := Nat.mod_lt _ (by norm_num)

/-! ### Zero-free words -/

lemma ZeroFreeWord.lt {j x : ℕ} (h : ZeroFreeWord j x) : x < 10 ^ j := h.1

lemma zeroFreeWord_zero_iff (x : ℕ) : ZeroFreeWord 0 x ↔ x = 0 := by
  simp [ZeroFreeWord]

/-- Removing the units digit. -/
lemma zeroFreeWord_succ {j x : ℕ} :
    ZeroFreeWord (j + 1) x ↔ x % 10 ≠ 0 ∧ ZeroFreeWord j (x / 10) := by
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨by simpa [digit_zero] using hd 0 (by omega), ?_, fun i hi => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rwa [pow_succ] at hx
    · rw [← digit_succ]
      exact hd (i + 1) (by omega)
  · rintro ⟨h0, hx, hd⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)] at hx
      rwa [pow_succ]
    · cases i with
      | zero => simpa [digit_zero] using h0
      | succ i =>
        rw [digit_succ]
        exact hd i (by omega)

/-- A window of `w` consecutive digits of a zero-free word is a zero-free word. -/
lemma ZeroFreeWord.window {n y i w : ℕ} (h : ZeroFreeWord n y) (hiw : i + w ≤ n) :
    ZeroFreeWord w (y / 10 ^ i % 10 ^ w) := by
  refine ⟨Nat.mod_lt _ (by positivity), fun t ht => ?_⟩
  rw [digit_mod_pow ht, digit_div_pow]
  exact h.2 _ (by omega)

/-- Putting a nonzero leading digit `e` in front of a `j`-digit word `z`. -/
lemma zeroFreeWord_lead {j e z : ℕ} (he : 1 ≤ e) (he9 : e ≤ 9) (hz : z < 10 ^ j) :
    ZeroFreeWord (j + 1) (e * 10 ^ j + z) ↔ ZeroFreeWord j z := by
  have hmod : (e * 10 ^ j + z) % 10 ^ j = z := by
    rw [Nat.mul_add_mod_of_lt hz]
  have hdiv : (e * 10 ^ j + z) / 10 ^ j = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hz, zero_add]
  have hpos : 0 < 10 ^ j := by positivity
  constructor
  · rintro ⟨-, hd⟩
    refine ⟨hz, fun i hi => ?_⟩
    rw [← hmod, digit_mod_pow hi]
    exact hd i (by omega)
  · rintro ⟨-, hd⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [pow_succ]; nlinarith
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← digit_mod_pow hi, hmod]
        exact hd i hi
      · rw [digit, hdiv, Nat.mod_eq_of_lt (by omega)]
        omega

/-! ### Repunits -/

lemma repunit_succ (j : ℕ) : repunit (j + 1) = 10 * repunit j + 1 := rfl

lemma nine_mul_repunit (j : ℕ) : 9 * repunit j + 1 = 10 ^ j := by
  induction j with
  | zero => simp [repunit]
  | succ j ih => rw [repunit_succ, pow_succ, ← ih]; ring

lemma repunit_lt (j : ℕ) : repunit j < 10 ^ j := by
  have := nine_mul_repunit j; omega

lemma repunit_mono {i j : ℕ} (h : i ≤ j) : repunit i ≤ repunit j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [repunit_succ]; omega

lemma le_repunit_self (j : ℕ) : j ≤ repunit j := by
  induction j with
  | zero => simp [repunit]
  | succ j ih => rw [repunit_succ]; omega

lemma zeroFreeWord_repunit (j : ℕ) : ZeroFreeWord j (repunit j) := by
  induction j with
  | zero => simp [zeroFreeWord_zero_iff, repunit]
  | succ j ih =>
    rw [zeroFreeWord_succ, repunit_succ]
    refine ⟨by omega, ?_⟩
    have : (10 * repunit j + 1) / 10 = repunit j := by omega
    rwa [this]

/-- Every zero-free `j`-digit word is at least the repunit `R_j`. -/
lemma ZeroFreeWord.repunit_le {j x : ℕ} (h : ZeroFreeWord j x) : repunit j ≤ x := by
  induction j generalizing x with
  | zero => simp [repunit]
  | succ j ih =>
    rw [zeroFreeWord_succ] at h
    have := ih h.2
    rw [repunit_succ]
    have := Nat.div_add_mod x 10
    omega

lemma not_zeroFreeWord_of_lt_repunit {j x : ℕ} (h : x < repunit j) : ¬ ZeroFreeWord j x :=
  fun hx => absurd hx.repunit_le (by omega)

/-- The word `99…9` (`j` nines) is zero-free. -/
lemma zeroFreeWord_nines (j : ℕ) : ZeroFreeWord j (10 ^ j - 1) := by
  induction j with
  | zero => simp [zeroFreeWord_zero_iff]
  | succ j ih =>
    have hpos : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [zeroFreeWord_succ, pow_succ]
    refine ⟨by omega, ?_⟩
    have : (10 ^ j * 10 - 1) / 10 = 10 ^ j - 1 := by omega
    rwa [this]

/-- `M ≤ R_j` if and only if `9M < 10^j`: the least such `j` is the number of digits of `9M`. -/
lemma le_repunit_iff (M j : ℕ) : M ≤ repunit j ↔ 9 * M < 10 ^ j := by
  have := nine_mul_repunit j; omega

/-! ### Numbers without a decimal zero -/

/-- `n` has no decimal digit `0`. (For `n = 0`, `Nat.digits 10 0 = []`.) -/
def NoZeroDigit (n : ℕ) : Prop := 0 ∉ Nat.digits 10 n

instance (n : ℕ) : Decidable (NoZeroDigit n) := inferInstanceAs (Decidable (0 ∉ _))

/-- A number has no decimal zero exactly when it is a zero-free word of its own length. -/
theorem noZeroDigit_iff (m : ℕ) :
    NoZeroDigit m ↔ ZeroFreeWord (Nat.digits 10 m).length m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [NoZeroDigit, zeroFreeWord_zero_iff]
    · rw [NoZeroDigit, Nat.digits_def' (by norm_num) hm, List.length_cons, zeroFreeWord_succ,
        List.mem_cons, not_or, ← NoZeroDigit, ih (m / 10) (Nat.div_lt_self hm (by norm_num))]
      constructor
      · rintro ⟨h0, h⟩; exact ⟨fun h' => h0 h'.symm, h⟩
      · rintro ⟨h0, h⟩; exact ⟨fun h' => h0 h'.symm, h⟩

end ZeroFreePowers
