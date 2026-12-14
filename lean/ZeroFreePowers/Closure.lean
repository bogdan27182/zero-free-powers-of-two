import ZeroFreePowers.Doubling

/-!
# Windows, carries and the closure part of Theorem 3.2

If `x` is multiplied by `M` and receives the carry `c`, the block of `x` at positions
`i, …, i + w - 1` receives the carry `carryIn M i x c` from the digits below it. This file
proves:

* every window of an allowed word is allowed;
* **Lemma 3.7**: a zero-free output of an `s`-digit block passes on the same carry as with
  incoming carry `0`, when `M ≤ R_s + gcd(M, 10^s)` and `M ≤ 10^s`;
* **Theorem 3.2 (closure)**: a word all of whose `(s+1)`-digit windows are allowed is allowed.
-/

namespace ZeroFreePowers

/-- The carry entering position `i` when `x` is multiplied by `M` with incoming carry `c`. -/
def carryIn (M i x c : ℕ) : ℕ := (M * (x % 10 ^ i) + c) / 10 ^ i

lemma carryIn_lt {M i x c : ℕ} (hc : c < M) : carryIn M i x c < M := by
  unfold carryIn
  have hpos : 0 < 10 ^ i := by positivity
  rw [Nat.div_lt_iff_lt_mul hpos]
  have : x % 10 ^ i + 1 ≤ 10 ^ i := Nat.mod_lt _ hpos
  nlinarith

/-- Dividing the product by `10^i` gives the product of the upper part plus the carry. -/
lemma mul_add_div_pow (M i x c : ℕ) :
    (M * x + c) / 10 ^ i = M * (x / 10 ^ i) + carryIn M i x c := by
  unfold carryIn
  have hpos : 0 < 10 ^ i := by positivity
  have hx : M * x + c = (M * (x % 10 ^ i) + c) + 10 ^ i * (M * (x / 10 ^ i)) := by
    have := Nat.mod_add_div x (10 ^ i)
    calc M * x + c = M * (x % 10 ^ i + 10 ^ i * (x / 10 ^ i)) + c := by rw [this]
      _ = _ := by ring
  rw [hx, Nat.add_mul_div_left _ _ hpos, Nat.add_comm]

/-- Reducing the upper part modulo `10^w` does not change the output modulo `10^w`. -/
lemma mul_add_mod_pow (M w y c : ℕ) : (M * y + c) % 10 ^ w = (M * (y % 10 ^ w) + c) % 10 ^ w := by
  conv_lhs => rw [← Nat.mod_add_div y (10 ^ w)]
  rw [show M * (y % 10 ^ w + 10 ^ w * (y / 10 ^ w)) + c
      = (M * (y % 10 ^ w) + c) + 10 ^ w * (M * (y / 10 ^ w)) by ring,
    Nat.add_mul_mod_self_left]

/-- The output block at positions `i, …, i + w - 1`. -/
lemma window_of_output (M i w x c : ℕ) :
    (M * x + c) / 10 ^ i % 10 ^ w = (M * (x / 10 ^ i % 10 ^ w) + carryIn M i x c) % 10 ^ w := by
  rw [mul_add_div_pow, mul_add_mod_pow]

/-- Digits `i, …, i + w - 1` of `m % 10^n` are those of `m` when `i + w ≤ n`. -/
lemma mod_pow_div_pow_mod {m n i w : ℕ} (h : i + w ≤ n) :
    m % 10 ^ n / 10 ^ i % 10 ^ w = m / 10 ^ i % 10 ^ w := by
  have hn : 10 ^ n = 10 ^ i * 10 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [hn, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega))

/-- Every window of an allowed word is allowed (with the carry it receives). -/
theorem Allowed.window {M n x i w : ℕ} (h : Allowed M n x) (hiw : i + w ≤ n) :
    Allowed M w (x / 10 ^ i % 10 ^ w) := by
  obtain ⟨c, hc, hz⟩ := h
  refine ⟨carryIn M i x c, carryIn_lt hc, ?_⟩
  have := hz.window hiw
  rwa [mod_pow_div_pow_mod hiw, window_of_output] at this

/-- **Lemma 3.7.** Let `p` be an `s`-digit word and `c < M`. If `M ≤ R_s + gcd(M, 10^s)`,
`M ≤ 10^s`, and the output `(M p + c) mod 10^s` is zero-free, then the carry passed upward is
`⌊M p / 10^s⌋`, as for the incoming carry `0`. -/
theorem carry_eq_of_zeroFree {M s p c : ℕ} (hMs : M ≤ repunit s + Nat.gcd M (10 ^ s))
    (hM10 : M ≤ 10 ^ s) (hc : c < M) (hz : ZeroFreeWord s ((M * p + c) % 10 ^ s)) :
    (M * p + c) / 10 ^ s = M * p / 10 ^ s := by
  set T := 10 ^ s with hT
  set g := Nat.gcd M T with hg
  have hTpos : 0 < T := by positivity
  set ρ := M * p % T with hρ
  have hρT : ρ < T := Nat.mod_lt _ hTpos
  have hdecomp : M * p + c = (ρ + c) + T * (M * p / T) := by
    have := Nat.mod_add_div (M * p) T; omega
  rw [hdecomp, Nat.add_mul_div_left _ _ hTpos]
  suffices hsmall : ρ + c < T by rw [Nat.div_eq_of_lt hsmall, zero_add]
  by_contra hbig
  push Not at hbig
  -- `g` divides `ρ` and `T`, so `T - ρ ≥ g`
  have hgρ : g ∣ ρ := (Nat.dvd_mod_iff (Nat.gcd_dvd_right M T)).2
    (Dvd.dvd.mul_right (Nat.gcd_dvd_left M T) p)
  have hgT : g ∣ T := Nat.gcd_dvd_right M T
  have hgap : g ≤ T - ρ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hgT hgρ)
  -- the output is then `ρ + c - T < R_s`
  have hout : (M * p + c) % T = ρ + c - T := by
    rw [hdecomp, Nat.add_mul_mod_self_left]
    rw [Nat.mod_eq_sub_mod hbig, Nat.mod_eq_of_lt (by omega)]
  rw [hout] at hz
  exact not_zeroFreeWord_of_lt_repunit (by omega) hz

/-- Lower digits: `x % 10^n` and `x` agree in the window at `i` when `i + w ≤ n`. -/
lemma window_mod {x n i w : ℕ} (h : i + w ≤ n) :
    x % 10 ^ n / 10 ^ i % 10 ^ w = x / 10 ^ i % 10 ^ w := mod_pow_div_pow_mod h

/-- Splitting a word below `10^(n+1)` into its leading digit and its lower `n` digits. -/
lemma zeroFreeWord_succ_top {n o : ℕ} (ho : o < 10 ^ (n + 1)) :
    ZeroFreeWord (n + 1) o ↔ o / 10 ^ n ≠ 0 ∧ ZeroFreeWord n (o % 10 ^ n) := by
  have hpos : 0 < 10 ^ n := by positivity
  have he : o / 10 ^ n < 10 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rwa [pow_succ, Nat.mul_comm] at ho
  have hsplit : o = o / 10 ^ n * 10 ^ n + o % 10 ^ n := (Nat.div_add_mod' o (10 ^ n)).symm
  constructor
  · intro h
    refine ⟨fun h0 => ?_, ?_⟩
    · have := h.2 n (by omega)
      rw [digit, h0, Nat.zero_mod] at this
      exact this rfl
    · simpa using h.window (i := 0) (w := n) (by omega)
  · rintro ⟨h0, hz⟩
    rw [hsplit]
    exact (zeroFreeWord_lead (e := o / 10 ^ n) (z := o % 10 ^ n) (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
      (Nat.mod_lt _ hpos)).2 hz

/-- **Theorem 3.2 (closure).** Assume the conclusion of Lemma 3.7 for `s`-digit blocks. Then
a word of `n ≥ s + 1` digits all of whose `(s+1)`-digit windows are allowed is allowed. -/
theorem allowed_of_windows {M s : ℕ}
    (hsame : ∀ p c, c < M → ZeroFreeWord s ((M * p + c) % 10 ^ s) →
      (M * p + c) / 10 ^ s = M * p / 10 ^ s) :
    ∀ n, s + 1 ≤ n → ∀ x, x < 10 ^ n →
      (∀ i, i + (s + 1) ≤ n → Allowed M (s + 1) (x / 10 ^ i % 10 ^ (s + 1))) →
      Allowed M n x := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx hwin
    have := hwin 0 (by omega)
    rwa [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx] at this
  | succ n hn ih =>
    intro x hx hwin
    have hpos : ∀ m, 0 < 10 ^ m := fun m => by positivity
    -- the lower `n` digits `y` of `x` are allowed with some carry `cy`
    set y := x % 10 ^ n with hy
    obtain ⟨cy, hcy, hzy⟩ := ih y (Nat.mod_lt _ (hpos n)) fun i hi => by
      rw [hy, window_mod hi]; exact hwin i (by omega)
    -- the top window `w = δ p` of `x` is allowed with some carry `cw`
    set t := n - s with ht
    obtain ⟨cw, hcw, hzw⟩ := hwin t (by omega)
    set w := x / 10 ^ t % 10 ^ (s + 1) with hw
    set p := y / 10 ^ t with hp
    set δ := x / 10 ^ n with hδ
    have hpw : w % 10 ^ s = p := by
      rw [hw, hp, hy]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega))]
      exact (window_mod (x := x) (n := n) (i := t) (w := s) (by omega)).symm.trans
        (by rw [Nat.mod_eq_of_lt]; exact Nat.div_lt_of_lt_mul (by
          rw [← pow_add, show t + s = n by omega]; exact Nat.mod_lt _ (hpos n)))
    have hwδ : w / 10 ^ s = δ := by
      rw [hw, Nat.mod_eq_of_lt, hδ, Nat.div_div_eq_div_mul, ← pow_add, show t + s = n by omega]
      rw [Nat.div_lt_iff_lt_mul (hpos t), ← pow_add, show s + 1 + t = n + 1 by omega]
      exact hx
    -- carry out of `y` equals the carry out of its top block `p`, which is `⌊M p / 10^s⌋`
    have hcarry_y : (M * y + cy) / 10 ^ n = M * p / 10 ^ s := by
      have h1 : (M * y + cy) / 10 ^ n = (M * p + carryIn M t y cy) / 10 ^ s := by
        rw [show 10 ^ n = 10 ^ t * 10 ^ s by rw [← pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, mul_add_div_pow]
      rw [h1]
      apply hsame p _ (carryIn_lt hcy)
      have hwin_y := hzy.window (i := t) (w := s) (by omega)
      rw [mod_pow_div_pow_mod (by omega), window_of_output] at hwin_y
      have hp' : y / 10 ^ t % 10 ^ s = p := by
        rw [Nat.mod_eq_of_lt]
        exact Nat.div_lt_of_lt_mul (by
          rw [← pow_add, show t + s = n by omega]; exact Nat.mod_lt _ (hpos n))
      rwa [hp'] at hwin_y
    -- in the history of `w`, the block `p` also passes on `⌊M p / 10^s⌋`,
    -- and the top output digit `(M δ + ⌊M p / 10^s⌋) mod 10` is nonzero
    have hcarry_w : (M * p + cw) / 10 ^ s = M * p / 10 ^ s := by
      apply hsame p cw hcw
      have := hzw.window (i := 0) (w := s) (by omega)
      rw [pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega)),
        mul_add_mod_pow, hpw] at this
      exact this
    have htop_w : (M * δ + M * p / 10 ^ s) % 10 ≠ 0 := by
      have hd := hzw.2 s (by omega)
      rw [digit, pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod, mul_add_div_pow, hwδ] at hd
      unfold carryIn at hd
      rwa [hpw, hcarry_w] at hd
    -- assemble: `x` is allowed with the carry `cy`
    refine ⟨cy, hcy, ?_⟩
    rw [zeroFreeWord_succ_top (Nat.mod_lt _ (hpos _))]
    refine ⟨?_, ?_⟩
    · rw [show 10 ^ (n + 1) = 10 ^ n * 10 by rw [pow_succ], Nat.mod_mul_right_div_self,
        mul_add_div_pow]
      unfold carryIn
      rw [← hy, hcarry_y, ← hδ]
      exact htop_w
    · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega)), mul_add_mod_pow, ← hy]
      exact hzy

end ZeroFreePowers
