import ZeroFreePowers.Powers

/-!
# Theorem 4.2: every 25 consecutive terms of an exponent progression contain a zero

For all `a ≥ 0` and `d ≥ 1`, one of the powers `2^(a + t d)`, `0 ≤ t < 25`, has a decimal
zero.

Write `d = 4e`, `d = 2e` with `e` odd, or `d = e` odd, and put `D = 4e` (the paper's `q d`)
and `v = ν₅(2^D - 1) = 1 + ν₅(e)`.

* If `4 ∣ d`, the 24 blocks of two digits above the last `v` digits of `2^(n + s D)`,
  `s < 24`, are distinct and lie in one class modulo `4` (`block_injective`, `block_modEq`).
  That class has 25 members and two of them, `c` and `c + 4`, are below `10`, so some power
  has a zero at position `v + 1`.
* Otherwise the five digits at position `v` of `2^(n + s D)`, `s < 5`, are the five digits of
  one parity, and the classes shifted by `2e` have the opposite parity (`parity_flip`), so a
  digit `0` occurs at position `v`.

The remaining 240 pairs with `d < 16` and `a < 16`, where some of these positions may lie
above the leading digit, are checked by the kernel.
-/

namespace ZeroFreePowers

/-! ### Zero digits -/

lemma ten_pow_le_two_pow {j e : ℕ} (h : 4 * j ≤ e) : 10 ^ j ≤ 2 ^ e :=
  calc 10 ^ j ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) j
    _ = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h

/-- A digit `0` below the leading digit is a decimal zero. -/
lemma not_noZeroDigit_of_digit {x i : ℕ} (h : digit x i = 0) (hx : 10 ^ (i + 1) ≤ x) :
    ¬ NoZeroDigit x := by
  rw [noZeroDigit_iff]
  intro hz
  have hi : i < (Nat.digits 10 x).length := by
    by_contra hle
    push Not at hle
    have h1 := (Nat.digits_length_le_iff (by norm_num) x).1 hle
    have h2 : 10 ^ i ≤ 10 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact hz.2 i hi h

/-! ### An executable test for a decimal zero -/

/-- `true` iff `n ≥ 10` has a digit `0` (the fuel bounds the number of digits). -/
def hasZeroDigitAux : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if n < 10 then false else n % 10 == 0 || hasZeroDigitAux f (n / 10)

lemma hasZeroDigitAux_iff :
    ∀ f n, (Nat.digits 10 n).length ≤ f → (hasZeroDigitAux f n = true ↔ ¬ NoZeroDigit n) := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hl : (Nat.digits 10 n).length = 0 := by omega
    have : n = 0 := Nat.digits_eq_nil_iff_eq_zero.1 (List.length_eq_zero_iff.1 hl)
    subst this
    simp [hasZeroDigitAux, NoZeroDigit]
  | succ f ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [hasZeroDigitAux, NoZeroDigit]
    rw [Nat.digits_def' (by norm_num) hpos, List.length_cons] at hn
    have hih := ih (n / 10) (by omega)
    unfold NoZeroDigit
    rw [Nat.digits_def' (by norm_num) hpos, List.mem_cons, not_not, ← not_not (a := 0 ∈ _),
      ← NoZeroDigit]
    by_cases h10 : n < 10
    · have : n / 10 = 0 := by omega
      simp [hasZeroDigitAux, h10, this, NoZeroDigit]
      omega
    · simp only [hasZeroDigitAux, h10, if_false, Bool.or_eq_true, beq_iff_eq, hih]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h

/-- An executable test: `hasZeroDigit n = true` iff `n` has a decimal zero. -/
def hasZeroDigit (n : ℕ) : Bool := hasZeroDigitAux n n

lemma hasZeroDigit_iff (n : ℕ) : hasZeroDigit n = true ↔ ¬ NoZeroDigit n :=
  hasZeroDigitAux_iff n n ((Nat.digits_length_le_iff (by norm_num) n).2
    (Nat.lt_pow_self (by norm_num)))

/-! ### Counting -/

lemma exists_eq_zero_of_injective_even {f : ℕ → ℕ}
    (hinj : ∀ s s', s < 5 → s' < 5 → f s = f s' → s = s') (hlt : ∀ s, s < 5 → f s < 10)
    (hev : ∀ s, s < 5 → f s % 2 = 0) : ∃ s, s < 5 ∧ f s = 0 := by
  classical
  have hcard : ((Finset.range 5).image f).card = 5 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro s hs s' hs' h
      exact hinj s s' (by simpa using hs) (by simpa using hs') h
  have hsub : (Finset.range 5).image f ⊆ (Finset.range 10).filter (fun b => b % 2 = 0) := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_range] at hs
    simp [hlt s hs, hev s hs]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have h0 : 0 ∈ (Finset.range 5).image f := by rw [heq]; decide
  obtain ⟨s, hs, hf⟩ := Finset.mem_image.1 h0
  exact ⟨s, by simpa using hs, hf⟩

lemma exists_lt_ten_of_injective_mod_four {f : ℕ → ℕ} {c : ℕ} (hc : c < 4)
    (hinj : ∀ s s', s < 24 → s' < 24 → f s = f s' → s = s') (hlt : ∀ s, s < 24 → f s < 100)
    (hmod : ∀ s, s < 24 → f s % 4 = c) : ∃ s, s < 24 ∧ f s < 10 := by
  classical
  by_contra hno
  push Not at hno
  have hcard : ((Finset.range 24).image f).card = 24 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro s hs s' hs' h
      exact hinj s s' (by simpa using hs) (by simpa using hs') h
  have hsub : (Finset.range 24).image f ⊆
      (Finset.range 100).filter (fun b => b % 4 = c ∧ 10 ≤ b) := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_range] at hs
    simp [hlt s hs, hmod s hs, hno s hs]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  interval_cases c <;> revert hle <;> decide

/-! ### The two mechanisms -/

section Mechanisms

variable {D v : ℕ} (hD : 1 ≤ D) (h5 : 5 ∣ 2 ^ D - 1) (hv : padicValNat 5 (2 ^ D - 1) = v)
include hD h5 hv

/-- Case `4 ∣ d`: a zero at position `v + 1` among 24 consecutive terms. -/
lemma exists_zero_of_two_digits {n : ℕ} (hn : 4 * (v + 2) ≤ n) :
    ∃ s, s < 24 ∧ ¬ NoZeroDigit (2 ^ (n + s * D)) := by
  have hn' : v + 2 ≤ n := by omega
  obtain ⟨s, hs, hlt⟩ := exists_lt_ten_of_injective_mod_four
    (f := fun s => block v 2 (2 ^ (n + s * D))) (c := block v 2 (2 ^ n) % 4)
    (Nat.mod_lt _ (by norm_num))
    (fun s s' hs hs' h => block_injective hD h5 hv hn' (by norm_num; omega) (by norm_num; omega) h)
    (fun s _ => by simpa [block] using Nat.mod_lt (2 ^ (n + s * D) / 10 ^ v) (by norm_num : 0 < 100))
    (fun s _ => by
      have := block_modEq hD h5 hv hn' s
      unfold Nat.ModEq at this
      norm_num at this
      exact this)
  refine ⟨s, hs, not_noZeroDigit_of_digit (i := v + 1) ?_ (ten_pow_le_two_pow (by nlinarith))⟩
  simp only [block] at hlt
  norm_num at hlt
  unfold digit
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  generalize 2 ^ (n + s * D) / 10 ^ v = y at hlt ⊢
  omega

/-- Odd parity at position `v`: a zero at position `v` among 5 terms. -/
lemma exists_zero_of_even {n : ℕ} (hn : 4 * (v + 1) ≤ n) (hpar : block v 1 (2 ^ n) % 2 = 0) :
    ∃ s, s < 5 ∧ ¬ NoZeroDigit (2 ^ (n + s * D)) := by
  have hn' : v + 1 ≤ n := by omega
  obtain ⟨s, hs, h0⟩ := exists_eq_zero_of_injective_even
    (f := fun s => block v 1 (2 ^ (n + s * D)))
    (fun s s' hs hs' h => block_injective hD h5 hv hn' (by norm_num; omega) (by norm_num; omega) h)
    (fun s _ => by simpa [block] using Nat.mod_lt (2 ^ (n + s * D) / 10 ^ v) (by norm_num : 0 < 10))
    (fun s _ => by
      have := block_modEq hD h5 hv hn' s
      unfold Nat.ModEq at this
      norm_num at this
      omega)
  refine ⟨s, hs, not_noZeroDigit_of_digit (i := v) ?_ (ten_pow_le_two_pow (by nlinarith))⟩
  simpa [block, digit] using h0

end Mechanisms

/-- If `2^E ≡ -1 (mod 5^v)`, the digits at position `v` of `2^n` and `2^(n+E)` have opposite
parities. -/
lemma parity_flip {v n E : ℕ} (hv1 : 1 ≤ v) (hn : v + 1 ≤ n) (hneg : 5 ^ v ∣ 2 ^ E + 1) :
    block v 1 (2 ^ n) % 2 ≠ block v 1 (2 ^ (n + E)) % 2 := by
  have hP : 0 < 2 ^ v := by positivity
  have hF : 0 < 5 ^ v := by positivity
  have hT := two_pow_mul_five_pow v
  -- the last `v` digits `w`, `w'` and the next digits `b`, `b'`
  set x := 2 ^ n with hx
  set x' := 2 ^ (n + E) with hx'
  have hsplit := mod_ten_pow_add v 1 x
  have hsplit' := mod_ten_pow_add v 1 x'
  set w := x % 10 ^ v
  set w' := x' % 10 ^ v
  set b := block v 1 x
  set b' := block v 1 x'
  -- divisibility by `2^(v+1)` of the last `v + 1` digits
  have hdvd1 : ∀ e, v + 1 ≤ e → 2 ^ (v + 1) ∣ 2 ^ e % 10 ^ (v + 1) := fun e he =>
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2 (pow_dvd_pow 2 he)
  have hA := hdvd1 n hn
  have hA' := hdvd1 (n + E) (by omega)
  rw [← hx, hsplit] at hA
  rw [← hx', hsplit'] at hA'
  -- `2^v` divides `w` and `w'`
  have hw2 : 2 ^ v ∣ w := (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2
    (pow_dvd_pow 2 (by omega))
  have hw2' : 2 ^ v ∣ w' := (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2
    (pow_dvd_pow 2 (by omega))
  obtain ⟨w0, hw0⟩ := hw2
  obtain ⟨w0', hw0'⟩ := hw2'
  -- `w + w' = 10^v`
  have hsum5 : 5 ^ v ∣ w + w' := by
    have hm : w + w' ≡ x + x' [MOD 5 ^ v] := by
      have h1 : w ≡ x [MOD 5 ^ v] := by
        have := (Nat.mod_modEq x (2 ^ v * 5 ^ v)).of_mul_left (2 ^ v)
        rwa [hT] at this
      have h2 : w' ≡ x' [MOD 5 ^ v] := by
        have := (Nat.mod_modEq x' (2 ^ v * 5 ^ v)).of_mul_left (2 ^ v)
        rwa [hT] at this
      exact h1.add h2
    have hx0 : 5 ^ v ∣ x + x' := by
      rw [hx, hx', pow_add, show 2 ^ n + 2 ^ n * 2 ^ E = 2 ^ n * (2 ^ E + 1) by ring]
      exact Dvd.dvd.mul_left hneg _
    exact (Nat.modEq_zero_iff_dvd.1 (hm.trans (Nat.modEq_zero_iff_dvd.2 hx0)))
  have hsum2 : 2 ^ v ∣ w + w' := ⟨w0 + w0', by rw [hw0, hw0']; ring⟩
  have hsum : 10 ^ v ∣ w + w' := by
    rw [← hT]; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow v v (by norm_num)) hsum2 hsum5
  have hwlt : w < 10 ^ v := Nat.mod_lt _ (by positivity)
  have hwlt' : w' < 10 ^ v := Nat.mod_lt _ (by positivity)
  have hwpos : ∀ e, 0 < 2 ^ e % 10 ^ v := by
    intro e
    by_contra h0
    have : 10 ^ v ∣ 2 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
    have h5 : 5 ∣ 2 ^ e := (dvd_pow_self 5 (by omega)).trans
      ((pow_dvd_pow_of_dvd (by norm_num : 5 ∣ 10) v).trans this)
    exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5) (by norm_num)
  have hwp : 0 < w := hwpos n
  have hwp' : 0 < w' := hwpos (n + E)
  obtain ⟨k, hk⟩ := hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [mul_zero] at hk; omega
      · rfl
    · have : 10 ^ v * 2 ≤ 10 ^ v * k := Nat.mul_le_mul_left _ hk2
      omega
  rw [hk1, mul_one] at hk
  -- `w0 + w0' = 5^v` is odd
  have hw00 : w0 + w0' = 5 ^ v := by
    have : 2 ^ v * (w0 + w0') = 2 ^ v * 5 ^ v := by rw [hT, mul_add, ← hw0, ← hw0', hk]
    exact Nat.eq_of_mul_eq_mul_left hP this
  have hodd : 5 ^ v % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  -- `b ≡ w0` and `b' ≡ w0'` modulo 2
  have hpar : ∀ c c0, 2 ^ (v + 1) ∣ 2 ^ v * c0 + 10 ^ v * c → (c0 + c) % 2 = 0 := by
    intro c c0 h
    rw [← hT, pow_succ, mul_assoc, ← mul_add] at h
    have h2 := Nat.dvd_of_mul_dvd_mul_left hP h
    have : 5 ^ v * c % 2 = c % 2 := by rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    omega
  have hb := hpar b w0 (by rw [← hw0]; simpa [pow_one] using hA)
  have hb' := hpar b' w0' (by rw [← hw0']; simpa [pow_one] using hA')
  omega

/-! ### Arithmetic facts for `D = 4e` -/

lemma five_dvd_two_pow_four_mul_sub_one (e : ℕ) : 5 ∣ 2 ^ (4 * e) - 1 := by
  have h : 2 ^ (4 * e) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow e
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).1 h.symm

lemma padicValNat_five_fifteen : padicValNat 5 15 = 1 := by
  rw [show (15 : ℕ) = 5 * 3 by rfl, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma v_eq {e : ℕ} (he : 1 ≤ e) : padicValNat 5 (2 ^ (4 * e) - 1) = 1 + padicValNat 5 e := by
  rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num,
    padicValNat_pow_sub_one (by norm_num) (by norm_num) (by omega)]
  norm_num [padicValNat_five_fifteen]

/-- For odd `e`, `2^(2e) ≡ -1 (mod 5^v)` where `v = ν₅(2^(4e) - 1)`. -/
lemma neg_one_of_odd {e : ℕ} (he : Odd e) :
    5 ^ padicValNat 5 (2 ^ (4 * e) - 1) ∣ 2 ^ (2 * e) + 1 := by
  set v := padicValNat 5 (2 ^ (4 * e) - 1) with hvdef
  have hdvd : 5 ^ v ∣ 2 ^ (4 * e) - 1 := pow_padicValNat_dvd
  have hfac : 2 ^ (4 * e) - 1 = (2 ^ (2 * e) + 1) * (2 ^ (2 * e) - 1) := by
    rw [show 4 * e = 2 * e * 2 by ring, pow_mul, ← Nat.sq_sub_sq, one_pow]
  rw [hfac] at hdvd
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hdvd
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
  obtain ⟨f, hf⟩ := he
  have : 2 ^ (2 * e) % 5 = 4 := by
    rw [hf, show 2 * (2 * f + 1) = 4 * f + 2 by ring, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  intro h5
  generalize 2 ^ (2 * e) = X at this h5
  omega

lemma four_mul_le_five_pow {ν : ℕ} (h : 2 ≤ ν) : 4 * (ν + 3) ≤ 5 ^ ν := by
  induction ν, h using Nat.le_induction with
  | base => norm_num
  | succ ν hν ih => rw [pow_succ]; omega

/-- The exponent bound needed for the digits used below to be actual digits. -/
lemma len_bound {e d : ℕ} (he : 1 ≤ e) (hed : e ≤ d) (hd : 16 ≤ d) :
    4 * (padicValNat 5 e + 3) ≤ d := by
  have h5 : 5 ^ padicValNat 5 e ≤ e := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  rcases Nat.lt_or_ge (padicValNat 5 e) 2 with h | h
  · omega
  · have := four_mul_le_five_pow h; omega

lemma padicValNat_small {e : ℕ} (he : 1 ≤ e) (he16 : e < 16) : padicValNat 5 e ≤ 1 := by
  have h5 : 5 ^ padicValNat 5 e ≤ e := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  by_contra h
  have : 5 ^ 2 ≤ 5 ^ padicValNat 5 e := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### The finite cases -/

/-- The 240 pairs `1 ≤ d < 16`, `a < 16`, checked by evaluation. -/
def smallCheck : Bool :=
  (List.range 16).all fun d => d == 0 ||
    (List.range 16).all fun a => (List.range 25).any fun t => hasZeroDigit (2 ^ (a + t * d))

theorem smallCheck_eq_true : smallCheck = true := by decide +kernel

lemma small_case {a d : ℕ} (hd : 1 ≤ d) (hd16 : d < 16) (ha : a < 16) :
    ∃ t, t < 25 ∧ ¬ NoZeroDigit (2 ^ (a + t * d)) := by
  have h := smallCheck_eq_true
  simp only [smallCheck, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h d hd16 with h1 | h1
  · omega
  · obtain ⟨t, ht, hz⟩ := h1 a ha
    exact ⟨t, ht, (hasZeroDigit_iff _).1 hz⟩

/-! ### Theorem 4.2 -/

/-- The case analysis on `d mod 4`, for a start `n = a + t₀ d` with enough digits. -/
lemma ap_core {a d t0 : ℕ} (hd : 1 ≤ d) (ht0 : t0 ≤ 1)
    (hlen : ∀ e, 1 ≤ e → e ≤ d → 4 * (padicValNat 5 e + 3) ≤ a + t0 * d) :
    ∃ t, t < 25 ∧ ¬ NoZeroDigit (2 ^ (a + t * d)) := by
  set n := a + t0 * d with hn
  have hmech : ∀ e, 1 ≤ e → e ≤ d →
      5 ∣ 2 ^ (4 * e) - 1 ∧ padicValNat 5 (2 ^ (4 * e) - 1) = 1 + padicValNat 5 e ∧
        4 * (padicValNat 5 (2 ^ (4 * e) - 1) + 2) ≤ n := fun e he hed =>
    ⟨five_dvd_two_pow_four_mul_sub_one e, v_eq he, by rw [v_eq he]; have := hlen e he hed; omega⟩
  rcases Nat.even_or_odd d with ⟨d2, hd2⟩ | hodd
  · rcases Nat.even_or_odd d2 with ⟨e, he⟩ | ⟨e', he'⟩
    · -- `d = 4e`: one class, two digits
      have he1 : 1 ≤ e := by omega
      obtain ⟨h5, hv, hlen'⟩ := hmech e he1 (by omega)
      obtain ⟨s, hs, hz⟩ := exists_zero_of_two_digits (D := 4 * e) (by omega) h5 rfl hlen'
      refine ⟨t0 + s, by omega, ?_⟩
      have : a + (t0 + s) * d = n + s * (4 * e) := by rw [hn]; subst hd2; subst he; ring
      rwa [this]
    · -- `d = 2e` with `e = 2e' + 1` odd: two classes, one digit
      set e := 2 * e' + 1 with hedef
      have he1 : 1 ≤ e := by omega
      obtain ⟨h5, hv, hlen'⟩ := hmech e he1 (by omega)
      have hv1 : 1 ≤ padicValNat 5 (2 ^ (4 * e) - 1) := by rw [hv]; omega
      by_cases hpar : block (padicValNat 5 (2 ^ (4 * e) - 1)) 1 (2 ^ n) % 2 = 0
      · obtain ⟨s, hs, hz⟩ := exists_zero_of_even (D := 4 * e) (by omega) h5 rfl (by omega) hpar
        refine ⟨t0 + 2 * s, by omega, ?_⟩
        have : a + (t0 + 2 * s) * d = n + s * (4 * e) := by rw [hn]; subst hd2; rw [he']; ring
        rwa [this]
      · have hflip := parity_flip hv1 (by omega) (neg_one_of_odd (e := e) ⟨e', rfl⟩) (n := n)
        obtain ⟨s, hs, hz⟩ := exists_zero_of_even (D := 4 * e) (n := n + 2 * e) (by omega) h5 rfl
          (by omega) (by omega)
        refine ⟨t0 + 1 + 2 * s, by omega, ?_⟩
        have : a + (t0 + 1 + 2 * s) * d = n + 2 * e + s * (4 * e) := by
          rw [hn]; subst hd2; rw [he']; ring
        rwa [this]
  · -- `d = e` odd: four classes, one digit
    have hv1 : 1 ≤ padicValNat 5 (2 ^ (4 * d) - 1) := by rw [v_eq hd]; omega
    obtain ⟨h5, hv, hlen'⟩ := hmech d hd le_rfl
    by_cases hpar : block (padicValNat 5 (2 ^ (4 * d) - 1)) 1 (2 ^ n) % 2 = 0
    · obtain ⟨s, hs, hz⟩ := exists_zero_of_even (D := 4 * d) (by omega) h5 rfl (by omega) hpar
      refine ⟨t0 + 4 * s, by omega, ?_⟩
      have : a + (t0 + 4 * s) * d = n + s * (4 * d) := by rw [hn]; ring
      rwa [this]
    · have hflip := parity_flip hv1 (by omega) (neg_one_of_odd hodd) (n := n)
      obtain ⟨s, hs, hz⟩ := exists_zero_of_even (D := 4 * d) (n := n + 2 * d) (by omega) h5 rfl
        (by omega) (by omega)
      refine ⟨t0 + 2 + 4 * s, by omega, ?_⟩
      have : a + (t0 + 2 + 4 * s) * d = n + 2 * d + s * (4 * d) := by rw [hn]; ring
      rwa [this]

/-- **Theorem 4.2.** For all `a ≥ 0` and `d ≥ 1`, at least one of the powers `2^(a + t d)`,
`0 ≤ t < 25`, contains a decimal zero. -/
theorem exists_zero_in_progression (a d : ℕ) (hd : 1 ≤ d) :
    ∃ t, t < 25 ∧ ¬ NoZeroDigit (2 ^ (a + t * d)) := by
  by_cases h16 : 16 ≤ d
  · exact ap_core hd (t0 := 1) le_rfl fun e he hed => by have := len_bound he hed h16; omega
  · by_cases ha : 16 ≤ a
    · refine ap_core hd (t0 := 0) (by omega) fun e he hed => ?_
      have := padicValNat_small he (by omega)
      omega
    · exact small_case hd (by omega) (by omega)

end ZeroFreePowers
