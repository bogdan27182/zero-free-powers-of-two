import ZeroFreePowers.Classification

/-!
# Theorem 3.2: the width of minimal forbidden words

For `M = 2^k` let `s` be the least `j ≥ 1` with `M ≤ R_j + gcd(M, 10^j)`. Then:

* every forbidden word contains a forbidden block of at most `s + 1` consecutive digits,
  so minimal forbidden words have at most `s + 1` digits;
* there is a minimal forbidden word with `s + 1` digits;
* `s = r` for `k ≥ 2`, so the longest minimal forbidden word has one more digit than `9 · 2^k`;
* for `k = 1`, `s = 1` and the longest minimal forbidden word has two digits.
-/

namespace ZeroFreePowers

/-! ### `gcd(2^k, 10^j)` -/

lemma two_pow_mul_five_pow (j : ℕ) : 2 ^ j * 5 ^ j = 10 ^ j := by
  rw [← mul_pow]; norm_num

lemma gcd_two_pow_ten_pow_le (k j : ℕ) : Nat.gcd (2 ^ k) (10 ^ j) ≤ 2 ^ j := by
  obtain ⟨m, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_left (2 ^ k) (10 ^ j))
  have h1 : 2 ^ m ∣ 10 ^ j := hg ▸ Nat.gcd_dvd_right _ _
  have h2 : 2 ^ m ∣ 2 ^ j * 5 ^ j := by rw [two_pow_mul_five_pow]; exact h1
  have hcop : Nat.Coprime (2 ^ m) (5 ^ j) := Nat.Coprime.pow m j (by norm_num)
  rw [hg]
  exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right h2)

lemma gcd_two_pow_ten_pow_of_le {k j : ℕ} (h : j ≤ k) : Nat.gcd (2 ^ k) (10 ^ j) = 2 ^ j :=
  le_antisymm (gcd_two_pow_ten_pow_le k j)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
      (Nat.dvd_gcd (pow_dvd_pow 2 h) (pow_dvd_pow_of_dvd (by norm_num) j)))

/-! ### The width `s` -/

lemma exists_sIndex (M : ℕ) : ∃ j, 1 ≤ j ∧ M ≤ repunit j + Nat.gcd M (10 ^ j) :=
  ⟨M + 1, by omega, by have := le_repunit_self (M + 1); omega⟩

/-- `s(M)`: the least `j ≥ 1` with `M ≤ R_j + gcd(M, 10^j)`. -/
def sIndex (M : ℕ) : ℕ := Nat.find (exists_sIndex M)

lemma sIndex_spec (M : ℕ) : 1 ≤ sIndex M ∧ M ≤ repunit (sIndex M) + Nat.gcd M (10 ^ sIndex M) :=
  Nat.find_spec (exists_sIndex M)

lemma lt_of_lt_sIndex {M j : ℕ} (hj : j < sIndex M) (hj1 : 1 ≤ j) :
    repunit j + Nat.gcd M (10 ^ j) < M := by
  have := Nat.find_min (exists_sIndex M) hj
  push Not at this
  exact this hj1

lemma repunit_add_two_pow_le (s : ℕ) : repunit s + 2 ^ s ≤ 10 ^ s := by
  have h9 := nine_mul_repunit s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [repunit]
  · have h5 : 5 ≤ 5 ^ s := Nat.le_self_pow (by omega) 5
    have h25 := two_pow_mul_five_pow s
    have : 2 ^ s * 5 ≤ 10 ^ s := h25 ▸ Nat.mul_le_mul_left _ h5
    omega

lemma two_pow_le_ten_pow_sIndex (k : ℕ) : 2 ^ k ≤ 10 ^ sIndex (2 ^ k) := by
  have := (sIndex_spec (2 ^ k)).2
  have := gcd_two_pow_ten_pow_le k (sIndex (2 ^ k))
  have := repunit_add_two_pow_le (sIndex (2 ^ k))
  omega

/-- Lemma 3.7 for `M = 2^k` and blocks of length `s`. -/
lemma carry_eq_sIndex {k p c : ℕ} (hc : c < 2 ^ k)
    (hz : ZeroFreeWord (sIndex (2 ^ k)) ((2 ^ k * p + c) % 10 ^ sIndex (2 ^ k))) :
    (2 ^ k * p + c) / 10 ^ sIndex (2 ^ k) = 2 ^ k * p / 10 ^ sIndex (2 ^ k) :=
  carry_eq_of_zeroFree (sIndex_spec _).2 (two_pow_le_ten_pow_sIndex k) hc hz

instance (M j p : ℕ) : Decidable (MinimalForbidden M j p) :=
  inferInstanceAs (Decidable (Forbidden M (j + 1) p ∧ Allowed M j (p % 10 ^ j) ∧
    Allowed M j (p / 10)))

/-! ### Closure and the upper bound on minimal forbidden words -/

/-- **Theorem 3.2 (first part).** Every forbidden word contains a forbidden block of at most
`s + 1` consecutive digits. -/
theorem exists_forbidden_window (k : ℕ) {n x : ℕ} (hx : x < 10 ^ n)
    (hF : Forbidden (2 ^ k) n x) :
    ∃ i w, w ≤ sIndex (2 ^ k) + 1 ∧ i + w ≤ n ∧ Forbidden (2 ^ k) w (x / 10 ^ i % 10 ^ w) := by
  by_cases hn : n ≤ sIndex (2 ^ k) + 1
  · exact ⟨0, n, hn, by omega, by rwa [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx]⟩
  · by_contra hall
    push Not at hall
    apply hF
    refine allowed_of_windows (fun p c hc hz => carry_eq_sIndex hc hz) n (by omega) x hx
      fun i hi => ?_
    have := hall i (sIndex (2 ^ k) + 1) le_rfl hi
    unfold Forbidden at this
    exact not_not.1 this

/-- Minimal forbidden words have at most `s + 1` digits. -/
theorem minimalForbidden_le_sIndex (k : ℕ) {j p : ℕ} (hp : p < 10 ^ (j + 1))
    (h : MinimalForbidden (2 ^ k) j p) : j ≤ sIndex (2 ^ k) := by
  by_contra hj
  push Not at hj
  obtain ⟨i, w, hw, hiw, hFw⟩ := exists_forbidden_window k hp h.1
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- the window lies in the suffix `p mod 10^j`
    apply hFw
    have := h.2.1.window (i := 0) (w := w) (by omega)
    rw [pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega))] at this
    rwa [pow_zero, Nat.div_one]
  · -- the window lies in the prefix `p / 10`
    apply hFw
    have := h.2.2.window (i := i - 1) (w := w) (by omega)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ', show i - 1 + 1 = i by omega] at this

/-! ### `s = r` for `k ≥ 2` -/

lemma five_pow_mod_24 (j : ℕ) : 5 ^ j % 24 = 1 ∨ 5 ^ j % 24 = 5 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

lemma five_pow_small_or_large (j : ℕ) : 5 ^ j ≤ 25 ∨ 125 ≤ 5 ^ j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · left
    calc 5 ^ j ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 25 := by norm_num
  · right
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) h

lemma rIndex_le (k : ℕ) (hk : 2 ≤ k) : rIndex (2 ^ k) ≤ k := by
  apply Nat.find_min'
  rw [le_repunit_iff]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ, pow_succ]; omega

/-- **Theorem 3.2: `s = r` for `k ≥ 2`.** -/
theorem sIndex_eq_rIndex {k : ℕ} (hk : 2 ≤ k) : sIndex (2 ^ k) = rIndex (2 ^ k) := by
  apply le_antisymm
  · apply Nat.find_min'
    exact ⟨rIndex_pos (Nat.one_le_two_pow), by have := le_repunit_rIndex (2 ^ k); omega⟩
  · by_contra hlt
    push Not at hlt
    set j := sIndex (2 ^ k) with hjdef
    obtain ⟨hj1, hspec⟩ := sIndex_spec (2 ^ k)
    rw [← hjdef] at hj1 hspec
    have hRj : repunit j < 2 ^ k := repunit_lt_of_lt_rIndex hlt
    have hrk := rIndex_le k hk
    have hjk : j < k := by omega
    rw [gcd_two_pow_ten_pow_of_le hjk.le] at hspec
    -- `j = r - 1`, since `R_j + 2^j ≤ R_{j+1}`
    have hj_r : j + 1 = rIndex (2 ^ k) := by
      by_contra hne
      have hR1 : repunit (j + 1) < 2 ^ k := repunit_lt_of_lt_rIndex (by omega)
      have h2j : 2 ^ j ≤ 10 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have := nine_mul_repunit j
      rw [repunit_succ] at hR1
      omega
    -- scale by `9 / 2^j`: `5^j ≤ 9 · 2^(k-j) ≤ 5^j + 8`
    obtain ⟨d, hd⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
    have h9 := nine_mul_repunit j
    have h10 := two_pow_mul_five_pow j
    have hP : 0 < 2 ^ j := by positivity
    rw [hd, pow_add] at hRj hspec
    have hlow : 5 ^ j ≤ 9 * 2 ^ d := by
      have : 2 ^ j * 5 ^ j ≤ 2 ^ j * (9 * 2 ^ d) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hP
    have hhigh : 9 * 2 ^ d < 5 ^ j + 9 := by
      have : 2 ^ j * (9 * 2 ^ d) < 2 ^ j * (5 ^ j + 9) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hmod := five_pow_mod_24 j
    have hsl := five_pow_small_or_large j
    have h5 : 5 ≤ 5 ^ j := Nat.le_self_pow (by omega) 5
    rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · interval_cases d <;> (norm_num at hlow hhigh ⊢; omega)
    · obtain ⟨e, he⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
      rw [he, pow_add] at hlow hhigh
      norm_num at hlow hhigh
      omega

/-! ### A minimal forbidden word of length `s + 1` -/

/-- An `r`-digit word whose output interval starts at `10^m - 2^m`, where `r = m + 1 ≤ k`. -/
lemma exists_start (k m : ℕ) (hmk : m + 1 ≤ k) :
    ∃ A, 2 ^ k * A % 10 ^ (m + 1) = 10 ^ m - 2 ^ m := by
  set r := m + 1 with hr
  -- `10^m - 2^m = 2^r b` with `b = (5^m - 1) / 2`
  obtain ⟨b, hb⟩ : ∃ b, 2 * b + 1 = 5 ^ m := by
    have : Odd (5 ^ m) := Odd.pow (by decide)
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.symm⟩
  have hB0 : 10 ^ m - 2 ^ m = 2 ^ r * b := by
    have : 2 ^ r * b + 2 ^ m = 10 ^ m := by
      rw [← two_pow_mul_five_pow, ← hb, hr, pow_succ]; ring
    omega
  -- invert `2^(k-r)` modulo `5^r`
  obtain ⟨inv, -, hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.Coprime.pow (k - r) r (by norm_num : Nat.Coprime 2 5))
    (Nat.one_lt_pow (by omega) (by norm_num))
  have hinv' : 2 ^ (k - r) * inv ≡ 1 [MOD 5 ^ r] := by
    unfold Nat.ModEq
    rw [hinv, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))]
  refine ⟨b * inv % 5 ^ r, ?_⟩
  have h1 : 2 ^ (k - r) * (b * inv % 5 ^ r) ≡ b [MOD 5 ^ r] := by
    calc 2 ^ (k - r) * (b * inv % 5 ^ r) ≡ 2 ^ (k - r) * (b * inv) [MOD 5 ^ r] :=
          (Nat.mod_modEq _ _).mul_left _
      _ = b * (2 ^ (k - r) * inv) := by ring
      _ ≡ b * 1 [MOD 5 ^ r] := hinv'.mul_left b
      _ = b := mul_one b
  have h2 := h1.mul_left' (2 ^ r)
  rw [← mul_assoc, ← pow_add, show r + (k - r) = k by omega, two_pow_mul_five_pow, ← hB0] at h2
  unfold Nat.ModEq at h2
  rw [h2, Nat.mod_eq_of_lt]
  have : 0 < 2 ^ m := by positivity
  have : 10 ^ m < 10 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **Theorem 3.2 (sharpness) for `k ≥ 2`.** There is a minimal forbidden word of length
`s + 1`. -/
theorem exists_minimalForbidden_sIndex {k : ℕ} (hk : 2 ≤ k) :
    ∃ p, p < 10 ^ (sIndex (2 ^ k) + 1) ∧ MinimalForbidden (2 ^ k) (sIndex (2 ^ k)) p := by
  have hsr := sIndex_eq_rIndex hk
  have hr2 : 2 ≤ rIndex (2 ^ k) := by
    by_contra h
    have h1 : rIndex (2 ^ k) ≤ 1 := by omega
    have h1' := le_repunit_rIndex (2 ^ k)
    have h2' := repunit_mono h1
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hR1 : repunit 1 = 1 := rfl
    omega
  obtain ⟨m, hm⟩ : ∃ m, rIndex (2 ^ k) = m + 1 := ⟨rIndex (2 ^ k) - 1, by omega⟩
  obtain ⟨A, hA⟩ := exists_start k m (by have := rIndex_le k hk; omega)
  -- the failure of the defining inequality of `s` at `m` gives `u < 10^m - 2^m`
  have hfail := lt_of_lt_sIndex (M := 2 ^ k) (j := m) (by omega) (by omega)
  rw [gcd_two_pow_ten_pow_of_le (by have := rIndex_le k hk; omega)] at hfail
  have hRm : repunit (m + 1) = 10 ^ m + repunit m := by
    have := nine_mul_repunit m; have := nine_mul_repunit (m + 1)
    rw [pow_succ] at *; omega
  have hM := le_repunit_rIndex (2 ^ k)
  have h2m : 0 < 2 ^ m := by positivity
  have h10m : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ, Nat.mul_comm]
  rw [hm] at hM
  set A' := A % 10 ^ (m + 1) with hA'def
  have hA' : 2 ^ k * A' % 10 ^ (m + 1) = 10 ^ m - 2 ^ m := by
    rw [hA'def, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hA]
  have hA'lt : A' < 10 ^ (m + 1) := Nat.mod_lt _ (by positivity)
  refine ⟨10 * A' + 0, ?_, ?_⟩
  · rw [hsr, hm, pow_succ 10 (m + 1)]
    omega
  · rw [hsr, minimalForbidden_iff Nat.one_le_two_pow (by norm_num : 0 < 10), hm, hA',
      mul_zero, add_zero, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, by omega⟩

/-- **Theorem 3.2 for `k = 1`.** `s = 1`, and `00` is a minimal forbidden word. -/
theorem sIndex_two : sIndex 2 = 1 := by
  apply le_antisymm
  · exact Nat.find_min' _ ⟨le_rfl, by decide⟩
  · exact (sIndex_spec 2).1

theorem minimalForbidden_00 : MinimalForbidden 2 1 0 := by decide

/-! ### The paper's formulation -/

/-- **Theorem 3.2.** At depth `k ≥ 2` the longest minimal forbidden word has exactly one more
digit than `9 · 2^k`: there is one with that many digits, and none has more. -/
theorem longest_minimalForbidden {k : ℕ} (hk : 2 ≤ k) :
    (∃ p, p < 10 ^ ((Nat.digits 10 (9 * 2 ^ k)).length + 1) ∧
        MinimalForbidden (2 ^ k) (Nat.digits 10 (9 * 2 ^ k)).length p) ∧
      ∀ j p, p < 10 ^ (j + 1) → MinimalForbidden (2 ^ k) j p →
        j ≤ (Nat.digits 10 (9 * 2 ^ k)).length := by
  rw [← rIndex_eq_digits_length, ← sIndex_eq_rIndex hk]
  exact ⟨exists_minimalForbidden_sIndex hk, fun j p hp h => minimalForbidden_le_sIndex k hp h⟩

/-- **Theorem 3.2, `k = 1`.** The longest minimal forbidden word has two digits. -/
theorem longest_minimalForbidden_one :
    MinimalForbidden 2 1 0 ∧ ∀ j p, p < 10 ^ (j + 1) → MinimalForbidden 2 j p → j ≤ 1 := by
  refine ⟨minimalForbidden_00, fun j p hp h => ?_⟩
  have := minimalForbidden_le_sIndex 1 hp h
  rwa [pow_one, sIndex_two] at this

/-- Why the definitions matter: if `2^k x` has no decimal zero, every block of `x` lying below
the number of digits of `2^k x` is allowed at depth `k`. With `x = 2^(N-k)`: every block of
`2^(N-k)` below the length of a zero-free `2^N` is allowed. -/
theorem allowed_of_noZeroDigit {k x : ℕ} (h : NoZeroDigit (2 ^ k * x)) {i w : ℕ}
    (hiw : i + w ≤ (Nat.digits 10 (2 ^ k * x)).length) :
    Allowed (2 ^ k) w (x / 10 ^ i % 10 ^ w) := by
  rw [noZeroDigit_iff] at h
  refine Allowed.window ⟨0, Nat.one_le_two_pow, ?_⟩ hiw
  rwa [add_zero, Nat.mod_eq_of_lt h.lt]

end ZeroFreePowers
