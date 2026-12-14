import ZeroFreePowers.Width

/-!
# Trailing digits of powers of two along a progression of exponents

Let `D ≥ 1` with `ν₅(2^D - 1) = v ≥ 1`. For an exponent `n ≥ v + m`, consider the powers
`2^(n + s D)`. Their last `v` digits do not depend on `s`, and the `m`-digit blocks just above
them, for `s < 5^m`, are pairwise distinct and congruent modulo `2^m`.

This is the mechanism behind Lemma 2.1 (the period of the last digits), Proposition 4.1,
Theorem 4.2 and Corollary 4.3.
-/

namespace ZeroFreePowers

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Lifting the exponent: `ν₅(g^t - 1) = ν₅(g - 1) + ν₅(t)` when `5 ∣ g - 1` and `g > 1`. -/
lemma padicValNat_pow_sub_one {g t : ℕ} (hg : 1 < g) (h5 : 5 ∣ g - 1) (ht : t ≠ 0) :
    padicValNat 5 (g ^ t - 1) = padicValNat 5 (g - 1) + padicValNat 5 t := by
  have := padicValNat.pow_sub_pow (p := 5) (x := g) (y := 1) (by decide) hg (by simpa using h5)
    (by omega) ht
  simpa using this

/-- If `ν₅(g - 1) = v`, then `g^t ≡ 1 (mod 5^(v+m))` exactly when `5^m ∣ t`. -/
lemma pow_modEq_one_iff {g v m t : ℕ} (hg : 1 < g) (h5 : 5 ∣ g - 1)
    (hv : padicValNat 5 (g - 1) = v) : g ^ t ≡ 1 [MOD 5 ^ (v + m)] ↔ 5 ^ m ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Nat.ModEq.refl]
  have hgt : 1 < g ^ t := Nat.one_lt_pow ht.ne' hg
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hgt.le,
    padicValNat_dvd_iff_le (by omega), padicValNat_pow_sub_one hg h5 ht.ne', hv,
    padicValNat_dvd_iff_le ht.ne']
  omega

/-- For exponents at least `j`, congruence modulo `10^j` is congruence modulo `5^j`. -/
lemma two_pow_modEq_ten_iff {n n' j : ℕ} (hn : j ≤ n) (hn' : j ≤ n') :
    2 ^ n ≡ 2 ^ n' [MOD 10 ^ j] ↔ 2 ^ n ≡ 2 ^ n' [MOD 5 ^ j] := by
  rw [← two_pow_mul_five_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow j j
    (by norm_num))]
  have h1 : 2 ^ n ≡ 0 [MOD 2 ^ j] := Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 hn)
  have h2 : 2 ^ n' ≡ 0 [MOD 2 ^ j] := Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 hn')
  exact ⟨fun h => h.2, fun h => ⟨h1.trans h2.symm, h⟩⟩

/-- The `m`-digit block of `x` just above its last `v` digits. -/
def block (v m x : ℕ) : ℕ := x / 10 ^ v % 10 ^ m

lemma mod_ten_pow_add (v m x : ℕ) : x % 10 ^ (v + m) = x % 10 ^ v + 10 ^ v * block v m x := by
  rw [pow_add, Nat.mod_mul]
  rfl

lemma one_lt_two_pow_D {D : ℕ} (hD : 1 ≤ D) : 1 < 2 ^ D := Nat.one_lt_two_pow (by omega)

section Progression

variable {D v m n : ℕ} (hD : 1 ≤ D) (h5 : 5 ∣ 2 ^ D - 1) (hv : padicValNat 5 (2 ^ D - 1) = v)
include hD h5 hv

/-- Along the progression, the powers agree modulo `5^v`. -/
lemma pow_prog_modEq_five (n s : ℕ) : 2 ^ (n + s * D) ≡ 2 ^ n [MOD 5 ^ v] := by
  have hg := (pow_modEq_one_iff (m := 0) (t := s) (one_lt_two_pow_D hD) h5 hv).2
    (by simp)
  rw [add_zero] at hg
  calc 2 ^ (n + s * D) = 2 ^ n * (2 ^ D) ^ s := by rw [pow_add, mul_comm s, pow_mul]
    _ ≡ 2 ^ n * 1 [MOD 5 ^ v] := hg.mul_left _
    _ = 2 ^ n := mul_one _

/-- The last `v` digits do not change along the progression (for `n ≥ v`). -/
lemma low_word_const (hn : v ≤ n) (s : ℕ) : 2 ^ (n + s * D) % 10 ^ v = 2 ^ n % 10 ^ v :=
  (two_pow_modEq_ten_iff (by omega) hn).2 (pow_prog_modEq_five hD h5 hv n s)

/-- The residues modulo `10^(v+m)` are pairwise distinct for `s < 5^m`. -/
lemma residue_injective (hn : v + m ≤ n) {s s' : ℕ} (hs : s < 5 ^ m) (hs' : s' < 5 ^ m)
    (h : 2 ^ (n + s * D) % 10 ^ (v + m) = 2 ^ (n + s' * D) % 10 ^ (v + m)) : s = s' := by
  wlog hle : s' ≤ s generalizing s s'
  · exact (this hs' hs h.symm (by omega)).symm
  by_contra hne
  have h5' := (two_pow_modEq_ten_iff (j := v + m) (by nlinarith) (by nlinarith)).1 h
  have hsplit : 2 ^ (n + s * D) = 2 ^ (n + s' * D) * (2 ^ D) ^ (s - s') := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [Nat.mul_comm D, Nat.sub_mul]
    have : s' * D ≤ s * D := Nat.mul_le_mul_right D hle
    omega
  rw [hsplit] at h5'
  have hcop : Nat.Coprime (5 ^ (v + m)) (2 ^ (n + s' * D)) := Nat.Coprime.pow _ _ (by norm_num)
  have hg1 : (2 ^ D) ^ (s - s') ≡ 1 [MOD 5 ^ (v + m)] :=
    Nat.ModEq.cancel_left_of_coprime hcop (by rw [mul_one]; exact h5')
  have hdvd := (pow_modEq_one_iff (one_lt_two_pow_D hD) h5 hv).1 hg1
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The blocks are pairwise distinct for `s < 5^m`. -/
lemma block_injective (hn : v + m ≤ n) {s s' : ℕ} (hs : s < 5 ^ m) (hs' : s' < 5 ^ m)
    (h : block v m (2 ^ (n + s * D)) = block v m (2 ^ (n + s' * D))) : s = s' := by
  apply residue_injective hD h5 hv hn hs hs'
  rw [mod_ten_pow_add, mod_ten_pow_add, h, low_word_const hD h5 hv (by omega),
    low_word_const hD h5 hv (by omega)]

/-- The blocks are congruent to each other modulo `2^m`. -/
lemma block_modEq (hn : v + m ≤ n) (s : ℕ) :
    block v m (2 ^ (n + s * D)) ≡ block v m (2 ^ n) [MOD 2 ^ m] := by
  have hdiv : ∀ e, v + m ≤ e → 2 ^ e % 10 ^ (v + m) ≡ 0 [MOD 2 ^ (v + m)] := by
    intro e he
    have h2 : 2 ^ (v + m) ∣ 10 ^ (v + m) := pow_dvd_pow_of_dvd (by norm_num) _
    exact Nat.modEq_zero_iff_dvd.2 ((Nat.dvd_mod_iff h2).2 (pow_dvd_pow 2 he))
  have h1 := hdiv _ (show v + m ≤ n + s * D by omega)
  have h0 := hdiv n hn
  rw [mod_ten_pow_add, low_word_const hD h5 hv (by omega)] at h1
  rw [mod_ten_pow_add] at h0
  have h2 := Nat.ModEq.add_left_cancel' _ (h1.trans h0.symm)
  rw [← two_pow_mul_five_pow, mul_assoc, mul_assoc, pow_add] at h2
  have h3 := Nat.ModEq.mul_left_cancel' (by positivity) h2
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by norm_num)) h3

end Progression

end ZeroFreePowers
