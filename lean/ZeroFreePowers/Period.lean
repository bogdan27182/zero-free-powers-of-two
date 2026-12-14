import ZeroFreePowers.Progression

/-!
# Lemma 2.1 (period of the last digits) and Proposition 4.1

* **Lemma 2.1.** `2` has order `P_j = 4 · 5^(j-1)` modulo `5^j`, and for exponents
  `n, n' ≥ j` the last `j` digits of `2^n` and `2^n'` agree exactly when `n ≡ n' (mod P_j)`.
* **Proposition 4.1.** Fix an ending of width `m ≥ 1`. Along its exponent class modulo `P_m`,
  every 25 consecutive members have, just above the ending, each two-digit word of one class
  `r` modulo 4 exactly once. Exactly `7, 3, 7, 2` of them (for `r = 0, 1, 2, 3`) have a digit
  `0` in one of these two positions.
-/

namespace ZeroFreePowers

/-- The period `P_j = 4 · 5^(j-1)`. -/
def period (j : ℕ) : ℕ := 4 * 5 ^ (j - 1)

lemma one_le_period (j : ℕ) : 1 ≤ period j := by
  rw [period]; have : 0 < 5 ^ (j - 1) := by positivity
  omega

lemma block_two_lt (v x : ℕ) : block v 2 x < 100 := by
  have := Nat.mod_lt (x / 10 ^ v) (show 0 < 10 ^ 2 by positivity)
  simpa [block] using this

lemma padicValNat_period_sub_one {j : ℕ} (hj : 1 ≤ j) :
    padicValNat 5 (2 ^ period j - 1) = j := by
  rw [period, v_eq (Nat.one_le_pow _ _ (by norm_num)), padicValNat.prime_pow]
  omega

/-- **Lemma 2.1 (order).** `2^a ≡ 1 (mod 5^j)` exactly when `P_j ∣ a`. -/
theorem two_pow_modEq_one_iff {j a : ℕ} (hj : 1 ≤ j) :
    2 ^ a ≡ 1 [MOD 5 ^ j] ↔ period j ∣ a := by
  constructor
  · intro h
    -- modulo 5, the order of 2 is 4
    have h5 : 2 ^ a % 5 = 1 := by
      have := h.of_dvd (dvd_pow_self 5 (by omega : j ≠ 0))
      exact this
    have h4 : a % 4 = 0 := by
      rw [← Nat.div_add_mod a 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at h5
      norm_num at h5
      have := Nat.mod_lt a (by norm_num : 0 < 4)
      interval_cases hr : a % 4 <;> simp_all
    obtain ⟨e, rfl⟩ : 4 ∣ a := Nat.dvd_of_mod_eq_zero h4
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num,
      show j = 1 + (j - 1) by omega] at h
    have := (pow_modEq_one_iff (m := j - 1) (by norm_num) (by norm_num)
      (by norm_num [padicValNat_five_fifteen])).1 h
    exact Nat.mul_dvd_mul_left 4 this
  · rintro ⟨k, rfl⟩
    rw [period, mul_assoc, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_mul,
      show j = 1 + (j - 1) by omega]
    have := (pow_modEq_one_iff (g := 16) (v := 1) (m := j - 1) (t := 5 ^ (j - 1)) (by norm_num)
      (by norm_num)
      (by norm_num [padicValNat_five_fifteen])).2 dvd_rfl
    simpa using this.pow k

/-- **Lemma 2.1 (period).** For `n, n' ≥ j`, the last `j` digits of `2^n` and `2^n'` agree
exactly when `n ≡ n' (mod P_j)`. -/
theorem two_pow_mod_eq_iff {j n n' : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (hn' : j ≤ n') :
    2 ^ n % 10 ^ j = 2 ^ n' % 10 ^ j ↔ n ≡ n' [MOD period j] := by
  change 2 ^ n ≡ 2 ^ n' [MOD 10 ^ j] ↔ _
  rw [two_pow_modEq_ten_iff hn hn']
  wlog hle : n' ≤ n generalizing n n'
  · rw [Nat.ModEq.comm, Nat.ModEq.comm (n := period j)]
    exact this hn' hn (by omega)
  have hsplit : 2 ^ n = 2 ^ n' * 2 ^ (n - n') := by rw [← pow_add]; congr 1; omega
  have hcop : Nat.Coprime (5 ^ j) (2 ^ n') := Nat.Coprime.pow _ _ (by norm_num)
  rw [hsplit, Nat.ModEq.comm (n := period j), Nat.modEq_iff_dvd' hle,
    ← two_pow_modEq_one_iff hj]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hcop (by rw [mul_one]; exact h)
  · intro h
    simpa using h.mul_left (2 ^ n')

/-! ### Proposition 4.1 -/

/-- A two-digit word (with a leading zero allowed) containing the digit `0`. -/
def HasZeroTwo (b : ℕ) : Prop := b < 10 ∨ b % 10 = 0

instance (b : ℕ) : Decidable (HasZeroTwo b) := inferInstanceAs (Decidable (_ ∨ _))

section Prop41

variable {m n : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n)
include hm hn

omit hm in
/-- The class modulo 4 of the two digits above the ending: `b ≡ -S / 2^m (mod 4)`. -/
lemma block_two_class :
    (block m 2 (2 ^ n) + 2 ^ n % 10 ^ m / 2 ^ m) % 4 = 0 := by
  have hdiv : 2 ^ (m + 2) ∣ 2 ^ n % 10 ^ (m + 2) :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2 (pow_dvd_pow 2 hn)
  rw [mod_ten_pow_add] at hdiv
  obtain ⟨w0, hw0⟩ : 2 ^ m ∣ 2 ^ n % 10 ^ m :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2 (pow_dvd_pow 2 (by omega))
  rw [hw0, ← two_pow_mul_five_pow, pow_add, mul_assoc, ← mul_add] at hdiv
  have h4 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv
  have h5 : 5 ^ m % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [hw0, Nat.mul_div_cancel_left _ (by positivity)]
  have : 5 ^ m * block m 2 (2 ^ n) % 4 = block m 2 (2 ^ n) % 4 := by
    rw [Nat.mul_mod, h5, one_mul, Nat.mod_mod]
  omega

/-- Along the class modulo `P_m`, the two digits above the ending stay in one class mod 4. -/
lemma block_two_modEq (s : ℕ) :
    block m 2 (2 ^ (n + s * period m)) % 4 = block m 2 (2 ^ n) % 4 := by
  have := block_modEq (m := 2) (one_le_period m) (five_dvd_two_pow_four_mul_sub_one _)
    (padicValNat_period_sub_one hm) hn s
  unfold Nat.ModEq at this
  norm_num at this
  exact this

/-- **Proposition 4.1 (exactly once).** Among 25 consecutive members of the class, the two
digits above the ending take each value of their class modulo 4 exactly once. -/
theorem two_digits_exactly_once {b : ℕ} (hb : b < 100) (hbc : b % 4 = block m 2 (2 ^ n) % 4) :
    ∃! s, s < 25 ∧ block m 2 (2 ^ (n + s * period m)) = b := by
  classical
  set f := fun s => block m 2 (2 ^ (n + s * period m)) with hf
  have hD : 1 ≤ period m := one_le_period m
  have hinj : ∀ s s', s < 25 → s' < 25 → f s = f s' → s = s' := fun s s' hs hs' h =>
    block_injective hD (five_dvd_two_pow_four_mul_sub_one _) (padicValNat_period_sub_one hm) hn
      (by norm_num; omega) (by norm_num; omega) h
  have hcard : ((Finset.range 25).image f).card = 25 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro s hs s' hs' h
      exact hinj s s' (by simpa using hs) (by simpa using hs') h
  have hsub : (Finset.range 25).image f ⊆
      (Finset.range 100).filter (fun b' => b' % 4 = block m 2 (2 ^ n) % 4) := by
    intro b' hb'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb'
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨block_two_lt m _, block_two_modEq hm hn s⟩
  have hc4 : block m 2 (2 ^ n) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard]
    generalize block m 2 (2 ^ n) % 4 = c at hc4 ⊢
    interval_cases c <;> decide)
  have hmem : b ∈ (Finset.range 25).image f := by
    rw [heq]; simp [hb, hbc]
  obtain ⟨s, hs, hfs⟩ := Finset.mem_image.1 hmem
  exact ⟨s, ⟨by simpa using hs, hfs⟩, fun s' ⟨hs', hfs'⟩ =>
    hinj s' s hs' (by simpa using hs) (hfs'.trans hfs.symm)⟩

/-- **Proposition 4.1 (counts).** Among 25 consecutive members of the class, the number of
powers with a digit `0` in the two positions above the ending is `7, 3, 7, 2` when the class
`r` of these two digits modulo 4 is `0, 1, 2, 3`. -/
theorem two_digits_zero_count :
    ((Finset.range 25).filter (fun s => HasZeroTwo (block m 2 (2 ^ (n + s * period m))))).card =
      [7, 3, 7, 2].getD (block m 2 (2 ^ n) % 4) 0 := by
  classical
  set f := fun s => block m 2 (2 ^ (n + s * period m)) with hf
  set c := block m 2 (2 ^ n) % 4 with hc
  have hD : 1 ≤ period m := one_le_period m
  have hinj : Set.InjOn f ↑(Finset.range 25) := fun s hs s' hs' h =>
    block_injective hD (five_dvd_two_pow_four_mul_sub_one _) (padicValNat_period_sub_one hm) hn
      (by norm_num; simpa using hs) (by norm_num; simpa using hs') h
  -- the image of `range 25` is the whole class
  have himage : (Finset.range 25).image f = (Finset.range 100).filter (fun b => b % 4 = c) := by
    ext b
    constructor
    · intro hb'
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb'
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨block_two_lt m _, block_two_modEq hm hn s⟩
    · intro hb'
      simp only [Finset.mem_filter, Finset.mem_range] at hb'
      obtain ⟨s, ⟨hs, hfs⟩, -⟩ := two_digits_exactly_once hm hn hb'.1 hb'.2
      exact Finset.mem_image.2 ⟨s, by simpa using hs, hfs⟩
  have hcount : ((Finset.range 25).filter (fun s => HasZeroTwo (f s))).card =
      (((Finset.range 100).filter (fun b => b % 4 = c)).filter HasZeroTwo).card := by
    rw [← himage, Finset.filter_image, Finset.card_image_of_injOn]
    exact hinj.mono (by intro s hs; simp at hs ⊢; exact hs.1)
  rw [hcount]
  have hc4 : c < 4 := Nat.mod_lt _ (by norm_num)
  generalize c = c' at hc4 ⊢
  interval_cases c' <;> decide

end Prop41

end ZeroFreePowers
