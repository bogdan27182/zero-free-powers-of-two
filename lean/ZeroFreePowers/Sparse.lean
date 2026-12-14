import ZeroFreePowers.Polynomial

/-!
# Inequality (5.1): a zero-free power has an exponent with many nonzero base-5 digits

Let `w₅(u)` count the nonzero base-5 digits of `u`, and let `T_0 = 32`, `T_{j+1} = 2^{T_j}`. If
`2^n` has no decimal zero, then `n ≤ T_{w₅(⌊n/4⌋)}` (`le_tower_of_noZeroDigit`). Since
`log*₂ T_j = j + 4`, this gives the paper's form `w₅(⌊n/4⌋) ≥ log*₂ n - 4`.

Write `n = 4u + r` and add the nonzero base-5 digits of `u` from the bottom, with their factor
4, to the partial exponent `e`. The power `2^e` has a *stable zero* at index `Z(e)`: the number
`D(e)` of digits of `2^e` for `e ≥ 2` (the first padding position), and `12` for `e ≤ 1`
(Theorem 5.1's constant). Every exponent `≡ e (mod 4 · 5^{Z(e)})` has a `0` at index `Z(e)`
(`stable_zero`). So the next nonzero digit of `u` must sit at an index below `Z(e)`, which
bounds the next partial exponent by `2^e` (or by `2^32` when `e < 20`).
-/

namespace ZeroFreePowers

/-- The number of nonzero base-5 digits. -/
def w5 (u : ℕ) : ℕ := ((Nat.digits 5 u).filter (· ≠ 0)).length

/-- `T_0 = 32`, `T_{j+1} = 2^{T_j}`. -/
def tower : ℕ → ℕ
  | 0 => 32
  | j + 1 => 2 ^ tower j

lemma w5_zero : w5 0 = 0 := by simp [w5]

lemma w5_rec {v : ℕ} (hv : 0 < v) : w5 v = (if v % 5 = 0 then 0 else 1) + w5 (v / 5) := by
  unfold w5
  rw [Nat.digits_def' (by norm_num) hv, List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all [Nat.add_comm]

lemma tower_ge (j : ℕ) : 32 ≤ tower j := by
  induction j with
  | zero => simp [tower]
  | succ j ih =>
    simp only [tower]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ tower j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### The stable zero -/

/-- The number of decimal digits of `2^e`. -/
def digitsLen (e : ℕ) : ℕ := (Nat.digits 10 (2 ^ e)).length

/-- The index of the stable zero of `2^e`. -/
def Zidx (e : ℕ) : ℕ := if e < 2 then 12 else digitsLen e

lemma two_pow_lt_digitsLen (e : ℕ) : 2 ^ e < 10 ^ digitsLen e :=
  Nat.lt_base_pow_length_digits (by norm_num)

lemma ten_pow_digitsLen_le (e : ℕ) : 10 ^ digitsLen e ≤ 10 * 2 ^ e :=
  Nat.base_pow_length_digits_le 10 (2 ^ e) (by norm_num) (by positivity)

lemma two_pow_lt_ten_pow_pred {e : ℕ} (he : 2 ≤ e) : 2 ^ e < 10 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    rw [show e + 1 - 1 = (e - 1) + 1 by omega, pow_succ, pow_succ]
    omega

lemma digitsLen_le {e : ℕ} (he : 2 ≤ e) : digitsLen e ≤ e - 1 :=
  (Nat.digits_length_le_iff (by norm_num) _).2 (two_pow_lt_ten_pow_pred he)

lemma digitsLen_le_six {e : ℕ} (he : e < 20) : digitsLen e ≤ 6 := by
  apply (Nat.digits_length_le_iff (by norm_num) _).2
  calc 2 ^ e ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ < 10 ^ 6 := by norm_num

/-- **The stable zero.** Every exponent `n ≡ e (mod 4 · 5^{Z(e)})` with `n > Z(e)` has the digit
`0` at index `Z(e)`. -/
lemma stable_zero {e n : ℕ} (hn : Zidx e + 1 ≤ n) (hmod : n ≡ e [MOD 4 * 5 ^ Zidx e]) :
    digit (2 ^ n) (Zidx e) = 0 := by
  unfold Zidx at *
  split_ifs at * with he
  · -- `e ≤ 1`: Theorem 5.1's constant gives a zero at index 12
    have hmod' : n ≡ 4 * 5 ^ 12 + e [MOD period 13] := by
      unfold period
      refine hmod.trans ?_
      unfold Nat.ModEq
      rw [show 4 * 5 ^ 12 + e = e + 4 * 5 ^ (13 - 1) * 1 by norm_num; ring,
        Nat.add_mul_mod_self_left]
    have h1 := (two_pow_mod_eq_iff (j := 13) (by norm_num) hn (by norm_num; omega)).2 hmod'
    have h2 := check_base_five e (by omega)
    rw [ending_eq (by norm_num; omega) (by norm_num; omega)] at h2
    rw [← digit_mod_pow (show 12 < 13 by norm_num), h1, digit, Nat.div_eq_of_lt h2]
  · -- `e ≥ 2`: the first padding position of `2^e`
    have hz := digitsLen_le (show 2 ≤ e by omega)
    have hlt := two_pow_lt_digitsLen e
    have hmod' : n ≡ e [MOD period (digitsLen e + 1)] := by
      unfold period; rwa [show digitsLen e + 1 - 1 = digitsLen e by omega]
    have h1 := (two_pow_mod_eq_iff (j := digitsLen e + 1) (by omega) hn (by omega)).2 hmod'
    have hlt' : 2 ^ e < 10 ^ (digitsLen e + 1) :=
      hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← digit_mod_pow (show digitsLen e < digitsLen e + 1 by omega), h1,
      Nat.mod_eq_of_lt hlt', digit, Nat.div_eq_of_lt hlt]

/-! ### The next partial exponent -/

lemma four_mul_le_two_pow {e : ℕ} (he : 4 ≤ e) : 4 * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega

/-- For `e ≥ 20`, a digit `c ≤ 4` at an index `s < D(e)` keeps the exponent below `2^e`. -/
lemma step_large {e s c : ℕ} (he : 20 ≤ e) (hs : s < digitsLen e) (hc : c ≤ 4) :
    e + 4 * c * 5 ^ s ≤ 2 ^ e := by
  obtain ⟨L, hL⟩ : ∃ L, L = digitsLen e := ⟨_, rfl⟩
  rw [← hL] at hs
  have hL7 : 7 ≤ L := by
    by_contra h
    push Not at h
    have h1 : 2 ^ e < 10 ^ 6 := by
      rw [hL] at h
      exact (two_pow_lt_digitsLen e).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 10 ^ 6 ≤ 2 ^ e := by
      calc 10 ^ 6 ≤ 2 ^ 20 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  have h10 : 10 ^ (L - 1) ≤ 2 ^ e := by
    have := ten_pow_digitsLen_le e
    rw [← hL, show L = (L - 1) + 1 by omega, pow_succ] at this
    omega
  have h64 : 64 * 5 ^ (L - 1) ≤ 10 ^ (L - 1) := by
    rw [← two_pow_mul_five_pow]
    have : 2 ^ 6 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right _ (by simpa using this)
  have h5s : 5 ^ s ≤ 5 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc' : 4 * c * 5 ^ s ≤ 16 * 5 ^ (L - 1) := Nat.mul_le_mul (by omega) h5s
  have h4e := four_mul_le_two_pow (show 4 ≤ e by omega)
  omega

lemma Zidx_le_twelve {e : ℕ} (he : e < 20) : Zidx e ≤ 12 := by
  unfold Zidx
  split_ifs
  · exact le_rfl
  · have := digitsLen_le_six he; omega

/-- If `e ≤ T_j` and the next nonzero digit `c` sits below the stable zero of `2^e`, the next
partial exponent is at most `T_{j+1}`. -/
lemma next_bound {e j s c : ℕ} (he : e ≤ tower j) (hs : s < Zidx e) (hc : c ≤ 4) :
    e + 4 * c * 5 ^ s ≤ tower (j + 1) := by
  have hT := tower_ge j
  show e + 4 * c * 5 ^ s ≤ 2 ^ tower j
  rcases Nat.lt_or_ge e 20 with h20 | h20
  · have hs12 : s ≤ 11 := by have := Zidx_le_twelve h20; omega
    have h5 : 5 ^ s ≤ 5 ^ 11 := Nat.pow_le_pow_right (by norm_num) hs12
    have : 4 * c * 5 ^ s ≤ 16 * 5 ^ 11 := Nat.mul_le_mul (by omega) h5
    calc e + 4 * c * 5 ^ s ≤ 19 + 16 * 5 ^ 11 := by omega
      _ ≤ 2 ^ 32 := by norm_num
      _ ≤ 2 ^ tower j := Nat.pow_le_pow_right (by norm_num) hT
  · have hZ : Zidx e = digitsLen e := by unfold Zidx; rw [if_neg (by omega)]
    rw [hZ] at hs
    calc e + 4 * c * 5 ^ s ≤ 2 ^ e := step_large h20 hs hc
      _ ≤ 2 ^ tower j := Nat.pow_le_pow_right (by norm_num) he

/-! ### The theorem -/

/-- Processing the base-5 digits of the remaining part `v` from position `s`, starting from the
partial exponent `e ≤ T_j`. -/
lemma le_tower_aux (n : ℕ) (hz : NoZeroDigit (2 ^ n)) :
    ∀ v s e j, n = e + 4 * 5 ^ s * v → e ≤ tower j → n ≤ tower (j + w5 v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro s e j hn he
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [mul_zero, add_zero] at hn
      rw [w5_zero, add_zero, hn]
      exact he
    · have hrec := w5_rec hv
      have hsplit : 4 * 5 ^ s * v = 4 * (v % 5) * 5 ^ s + 4 * 5 ^ (s + 1) * (v / 5) := by
        conv_lhs => rw [← Nat.mod_add_div v 5]
        ring
      have hlt : v / 5 < v := Nat.div_lt_self hv (by norm_num)
      by_cases hc : v % 5 = 0
      · have hn' : n = e + 4 * 5 ^ (s + 1) * (v / 5) := by rw [hn, hsplit, hc]; ring
        rw [hrec, if_pos hc, zero_add]
        exact ih _ hlt (s + 1) e j hn' he
      · -- the nonzero digit at position `s` lies below the stable zero of `2^e`
        have hs : s < Zidx e := by
          by_contra hge
          push Not at hge
          have h5s : 1 ≤ 5 ^ s := Nat.one_le_pow _ _ (by norm_num)
          have hbig : 4 * 5 ^ s ≤ n := by
            rw [hn]; nlinarith
          have hs5 : s < 5 ^ s := Nat.lt_pow_self (by norm_num)
          have hmod : n ≡ e [MOD 4 * 5 ^ Zidx e] := by
            unfold Nat.ModEq
            have hfac : 4 * 5 ^ s * v = 4 * 5 ^ Zidx e * (5 ^ (s - Zidx e) * v) := by
              conv_lhs => rw [show s = Zidx e + (s - Zidx e) by omega]
              rw [pow_add]; ring
            rw [hn, hfac, Nat.add_mul_mod_self_left]
          have hz0 := stable_zero (e := e) (n := n) (by omega) hmod
          exact not_noZeroDigit_of_digit hz0 (ten_pow_le_two_pow (by omega)) hz
        have he' := next_bound he hs (show v % 5 ≤ 4 by omega)
        have hn' : n = (e + 4 * (v % 5) * 5 ^ s) + 4 * 5 ^ (s + 1) * (v / 5) := by
          rw [hn, hsplit]; ring
        rw [hrec, if_neg hc, show j + (1 + w5 (v / 5)) = j + 1 + w5 (v / 5) by ring]
        exact ih _ hlt (s + 1) _ (j + 1) hn' he'

/-- **Inequality (5.1).** If `2^n` has no decimal zero, then `n ≤ T_{w₅(⌊n/4⌋)}`, where
`T_0 = 32` and `T_{j+1} = 2^{T_j}`. Since `log*₂ T_j = j + 4`, this gives
`w₅(⌊n/4⌋) ≥ log*₂ n - 4`. -/
theorem le_tower_of_noZeroDigit {n : ℕ} (hz : NoZeroDigit (2 ^ n)) : n ≤ tower (w5 (n / 4)) := by
  have := le_tower_aux n hz (n / 4) 0 (n % 4) 0 (by rw [pow_zero, mul_one]; omega)
    (by have := tower_ge 0; omega)
  simpa using this

/-- Contrapositive form: an exponent above `T_j` with `w₅(⌊n/4⌋) ≤ j` gives a power with a zero. -/
theorem not_noZeroDigit_of_lt_tower {n j : ℕ} (hn : tower j < n) (hw : w5 (n / 4) ≤ j) :
    ¬ NoZeroDigit (2 ^ n) := by
  intro hz
  have h1 := le_tower_of_noZeroDigit hz
  have hmono : ∀ a b, a ≤ b → tower a ≤ tower b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have : tower b ≤ 2 ^ tower b := (Nat.lt_two_pow_self).le
      exact ih.trans this
  have := hmono _ _ hw
  omega

end ZeroFreePowers
