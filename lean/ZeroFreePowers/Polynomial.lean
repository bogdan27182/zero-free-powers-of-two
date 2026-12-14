import ZeroFreePowers.Period

/-!
# Theorem 5.1: a fixed suffix test for exponents `4 a^d + r`

`K(d)` is the least `K` such that for every sufficiently large `a` and every `0 ≤ r ≤ 3`,
one of the last `K` decimal digits of `2^(4 a^d + r)` is zero. This file proves the two
finite cases of Theorem 5.1, for every `a ≥ 2`:

* if `100 ∣ d`, then `K(d) = 13`;
* if `4 ∤ d` and `5^37 ∣ d`, then `K(d) = 39`.

By Lemma 2.1, the last `j` digits of `2^(4u + r)` depend only on `u mod 5^(j-1)`. For a base
`a` prime to 5, `a^d mod 5^38` depends only on `a mod 5` and on `d mod 4 · 5^37`
(`pow_five_pow_modEq` and Euler's theorem). This reduces each case to finitely many
residues, whose stable endings the kernel computes by modular exponentiation.
The infinite case `K(d) = ∞` for the remaining `d` is not formalized here yet.
-/

namespace ZeroFreePowers

/-! ### Modular exponentiation -/

/-- `powMod b e m f = b^e mod m` when `e < 2^f` (binary exponentiation, `f` bounds the bits). -/
def powMod (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | f + 1 =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * powMod (b * b % m) (e / 2) m f % m
    else powMod (b * b % m) (e / 2) m f

theorem powMod_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → powMod b e m f = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    simp only [powMod]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ he2, ← Nat.pow_mod, Nat.mul_mod_mod]
      congr 1
      conv_rhs => rw [← Nat.div_add_mod e 2, h1, pow_succ, pow_mul]
      ring
    · rw [ih _ _ he2, ← Nat.pow_mod]
      congr 1
      have h2 : e % 2 = 0 := by omega
      conv_rhs => rw [← Nat.div_add_mod e 2, h2, add_zero, pow_mul]
      ring

/-- For `e ≥ j`, the last `j` digits of `2^e` are `2^j (2^(e-j) mod 5^j)`. -/
lemma two_pow_mod_ten_pow {e j : ℕ} (h : j ≤ e) : 2 ^ e % 10 ^ j = 2 ^ j * (2 ^ (e - j) % 5 ^ j) := by
  rw [← two_pow_mul_five_pow, show 2 ^ e = 2 ^ j * 2 ^ (e - j) by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_left]

/-- The last `j` digits of `2^(4u + r)` depend only on `u mod 5^(j-1)` (Lemma 2.1). -/
lemma two_pow_mod_of_modEq {j u u' r : ℕ} (hj : 1 ≤ j) (h : u ≡ u' [MOD 5 ^ (j - 1)])
    (hu : j ≤ 4 * u + r) (hu' : j ≤ 4 * u' + r) :
    2 ^ (4 * u + r) % 10 ^ j = 2 ^ (4 * u' + r) % 10 ^ j := by
  rw [two_pow_mod_eq_iff hj hu hu', period]
  exact (h.mul_left' 4).add_right r

/-- `x ≡ y (mod 5)` implies `x^(5^k) ≡ y^(5^k) (mod 5^(k+1))`. -/
lemma pow_five_pow_modEq {a c : ℕ} (h : a ≡ c [MOD 5]) (k : ℕ) :
    a ^ 5 ^ k ≡ c ^ 5 ^ k [MOD 5 ^ (k + 1)] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast at h ⊢
  exact_mod_cast dvd_sub_pow_of_dvd_sub (p := 5) (a := (c : ℤ)) (b := (a : ℤ)) (by exact_mod_cast h) k

/-- Euler's theorem modulo `5^38`. -/
lemma pow_euler_five {c : ℕ} (hc : ¬ 5 ∣ c) : c ^ (4 * 5 ^ 37) ≡ 1 [MOD 5 ^ 38] := by
  have hcop : Nat.Coprime c (5 ^ 38) :=
    Nat.Coprime.pow_right 38 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hc))
  have := Nat.ModEq.pow_totient hcop
  rwa [Nat.totient_prime_pow (by norm_num) (by norm_num), show 5 ^ (38 - 1) * (5 - 1) = 4 * 5 ^ 37
    by norm_num] at this

/-- For `a` prime to 5 and `d = 5^37 d'`, `a^d ≡ c^(5^37 k) (mod 5^38)`, where `c = a mod 5`
and `k = d' mod 4`. -/
lemma pow_reduce {a d' : ℕ} (ha : ¬ 5 ∣ a) :
    a ^ (5 ^ 37 * d') ≡ (a % 5) ^ (5 ^ 37 * (d' % 4)) [MOD 5 ^ 38] := by
  have hc : ¬ 5 ∣ a % 5 := by omega
  have h1 : a ^ (5 ^ 37 * d') ≡ (a % 5) ^ (5 ^ 37 * d') [MOD 5 ^ 38] := by
    rw [pow_mul, pow_mul]
    exact (pow_five_pow_modEq (Nat.mod_modEq a 5).symm 37).pow d'
  refine h1.trans ?_
  conv_lhs => rw [← Nat.div_add_mod d' 4]
  rw [mul_add, pow_add, show 5 ^ 37 * (4 * (d' / 4)) = 4 * 5 ^ 37 * (d' / 4) by ring, pow_mul]
  calc ((a % 5) ^ (4 * 5 ^ 37)) ^ (d' / 4) * (a % 5) ^ (5 ^ 37 * (d' % 4))
      ≡ 1 ^ (d' / 4) * (a % 5) ^ (5 ^ 37 * (d' % 4)) [MOD 5 ^ 38] :=
        ((pow_euler_five hc).pow _).mul_right _
    _ = (a % 5) ^ (5 ^ 37 * (d' % 4)) := by rw [one_pow, one_mul]

/-! ### Finite computations -/

/-- `true` iff one of the digits at positions `0, …, K-1` of `x` is `0`. -/
def zeroBelow (x K : ℕ) : Bool := (List.range K).any fun i => digit x i == 0

lemma zeroBelow_iff (x K : ℕ) : zeroBelow x K = true ↔ ∃ i, i < K ∧ digit x i = 0 := by
  simp [zeroBelow]

/-- The ending of width `j` of `2^e` for `e ≥ j`, computed by modular exponentiation. -/
def ending (e j : ℕ) : ℕ := 2 ^ j * powMod 2 (e - j) (5 ^ j) 128

lemma ending_eq {e j : ℕ} (hj : j ≤ e) (he : e - j < 2 ^ 128) : ending e j = 2 ^ e % 10 ^ j := by
  rw [ending, powMod_eq _ _ _ _ he, two_pow_mod_ten_pow hj]

/-- Bases divisible by 5: the endings of width 13 for `u ≡ 0 (mod 5^12)` are below `10^12`. -/
theorem check_base_five : ∀ r, r < 4 → ending (4 * 5 ^ 12 + r) 13 < 10 ^ 12 := by decide +kernel

theorem check_sharp_13 : ending (4 * 5 ^ 12 + 1) 13 % 10 ^ 12 = 163574218752 ∧
    ∀ i, i < 12 → digit 163574218752 i ≠ 0 := by decide +kernel

/-- Bases prime to 5 with `4 ∤ d`, `5^37 ∣ d`: the 48 cases `c = a mod 5`, `k = d' mod 4`,
`r`, each with a zero among the last 39 digits. -/
def check39 : Bool :=
  (List.range 5).all fun c => c == 0 || (List.range 4).all fun k => k == 0 ||
    (List.range 4).all fun r =>
      zeroBelow (ending (4 * (powMod c (5 ^ 37 * k) (5 ^ 38) 128 + 5 ^ 38) + r) 39) 39

theorem check39_eq_true : check39 = true := by decide +kernel

/-- The sharp cases for `39`: `a^d ≡ -1 (mod 5^38)`, and the last 38 digits are zero-free. -/
theorem check_sharp_39 :
    (∀ ck ∈ [(4, 1), (4, 3), (2, 2)], powMod ck.1 (5 ^ 37 * ck.2) (5 ^ 38) 128 = 5 ^ 38 - 1) ∧
    ∀ i, i < 38 → digit (ending (4 * (5 ^ 38 - 1 + 5 ^ 38)) 39) i ≠ 0 := by decide +kernel

/-! ### The theorem -/

/-- `ForcesZero d K`: for all sufficiently large `a` and every `r ≤ 3`, one of the last `K`
digits of `2^(4 a^d + r)` is zero. `K(d)` is the least such `K`. -/
def ForcesZero (d K : ℕ) : Prop :=
  ∃ a0, ∀ a, a0 ≤ a → ∀ r, r < 4 → ∃ i, i < K ∧ digit (2 ^ (4 * a ^ d + r)) i = 0

/-- The last 13 digits for a base divisible by 5, when `d ≥ 12`. -/
lemma ending_base_five {a d r : ℕ} (ha1 : 1 ≤ a) (ha : 5 ∣ a) (hd : 12 ≤ d) (hr : r < 4) :
    2 ^ (4 * a ^ d + r) % 10 ^ 13 = ending (4 * 5 ^ 12 + r) 13 := by
  have hdvd : 5 ^ 12 ∣ a ^ d := (pow_dvd_pow 5 hd).trans (pow_dvd_pow_of_dvd ha d)
  have hpos : 5 ^ 12 ≤ a ^ d := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd
  rw [ending_eq (by omega) (by norm_num; omega)]
  apply two_pow_mod_of_modEq (by norm_num) _ (by omega) (by omega)
  show a ^ d % 5 ^ 12 = 5 ^ 12 % 5 ^ 12
  rw [Nat.mod_self]
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- Fermat modulo 5. -/
lemma pow_four_mod_five {a : ℕ} (ha : ¬ 5 ∣ a) : a ^ 4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by norm_num : 0 < 5)
  have h0 : a % 5 ≠ 0 := by omega
  interval_cases hc : a % 5 <;> simp_all

/-- Bases prime to 5 with `100 ∣ d`: `a^d ≡ 1 (mod 5^3)`, so the last 4 digits of
`2^(4 a^d + r)` are those of `2^(4 + r)`. -/
lemma ending_unit_100 {a d r : ℕ} (ha2 : 2 ≤ a) (ha : ¬ 5 ∣ a) (hd : 100 ∣ d) :
    2 ^ (4 * a ^ d + r) % 10 ^ 4 = 2 ^ (4 * 1 + r) % 10 ^ 4 := by
  have h1 : 1 ≤ a ^ d := Nat.one_le_pow _ _ (by omega)
  apply two_pow_mod_of_modEq (by norm_num) _ (by omega) (by omega)
  obtain ⟨t, rfl⟩ : 4 ∣ d := (by norm_num : 4 ∣ 100).trans hd
  have h25 : 5 ^ 2 ∣ t := by
    have : 4 * 25 ∣ 4 * t := hd
    simpa using Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  have hg : 1 < a ^ 4 := by
    calc 1 < 2 ^ 4 := by norm_num
      _ ≤ a ^ 4 := Nat.pow_le_pow_left ha2 4
  have hf := pow_four_mod_five ha
  have h5 : 5 ∣ a ^ 4 - 1 := by omega
  have hv1 : 1 ≤ padicValNat 5 (a ^ 4 - 1) := one_le_padicValNat_of_dvd (by omega) h5
  have := (pow_modEq_one_iff (g := a ^ 4) (m := 2) (t := t) hg h5 rfl).2 h25
  rw [pow_mul]
  exact this.of_dvd (pow_dvd_pow 5 (by omega))

theorem check_unit_100 : ∀ r, r < 4 → digit (2 ^ (4 * 1 + r) % 10 ^ 4) 3 = 0 := by decide

/-- `a^d` for `a ≥ 2` and `d ≥ 1` is at least `a ≥ 2`; with `5^37 ∣ d` it is at least 16. -/
lemma sixteen_le_pow {a d' : ℕ} (ha2 : 2 ≤ a) (hd' : d' ≠ 0) : 16 ≤ a ^ (5 ^ 37 * d') := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ a ^ 4 := Nat.pow_le_pow_left ha2 4
    _ ≤ a ^ (5 ^ 37 * d') := Nat.pow_le_pow_right (by omega) (by
        have : 1 ≤ d' := Nat.one_le_iff_ne_zero.2 hd'
        have : 4 ≤ 5 ^ 37 := by norm_num
        nlinarith)

lemma powMod_lt_of {b e m f : ℕ} (hm : 0 < m) (he : e < 2 ^ f) : powMod b e m f < m := by
  rw [powMod_eq _ _ _ _ he]; exact Nat.mod_lt _ hm

/-- Bases prime to 5 with `d = 5^37 d'`: the last 39 digits are determined by `a mod 5` and
`d' mod 4`. -/
lemma ending_unit_39 {a d' r : ℕ} (ha2 : 2 ≤ a) (ha : ¬ 5 ∣ a) (hd' : d' ≠ 0) (hr : r < 4) :
    2 ^ (4 * a ^ (5 ^ 37 * d') + r) % 10 ^ 39 =
      ending (4 * (powMod (a % 5) (5 ^ 37 * (d' % 4)) (5 ^ 38) 128 + 5 ^ 38) + r) 39 := by
  have hk : 5 ^ 37 * (d' % 4) < 2 ^ 128 := by
    have : d' % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have : 5 ^ 37 * (d' % 4) ≤ 5 ^ 37 * 3 := Nat.mul_le_mul_left _ (by omega)
    calc 5 ^ 37 * (d' % 4) ≤ 5 ^ 37 * 3 := this
      _ < 2 ^ 128 := by norm_num
  have hU := powMod_lt_of (b := a % 5) (by positivity : 0 < 5 ^ 38) hk
  have h16 := sixteen_le_pow ha2 hd'
  rw [ending_eq (by omega) (by
    have : 4 * (powMod (a % 5) (5 ^ 37 * (d' % 4)) (5 ^ 38) 128 + 5 ^ 38) + r - 39
        < 8 * 5 ^ 38 + 4 := by omega
    calc _ < 8 * 5 ^ 38 + 4 := this
      _ < 2 ^ 128 := by norm_num)]
  apply two_pow_mod_of_modEq (by norm_num) _ (by omega) (by omega)
  refine (pow_reduce ha).trans ?_
  rw [powMod_eq _ _ _ _ hk]
  show _ % 5 ^ 38 = _ % 5 ^ 38
  rw [Nat.add_mod_right, Nat.mod_mod]

/-- **Theorem 5.1, `100 ∣ d`, upper bound.** For every `a ≥ 2` and `r ≤ 3`, one of the last 13
digits of `2^(4 a^d + r)` is zero. -/
theorem forcesZero_13 {d : ℕ} (hd : 100 ∣ d) (hd0 : d ≠ 0) : ForcesZero d 13 := by
  have h100 : 100 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hd
  refine ⟨2, fun a ha r hr => ?_⟩
  by_cases h5 : 5 ∣ a
  · refine ⟨12, by norm_num, ?_⟩
    rw [← digit_mod_pow (show 12 < 13 by norm_num), ending_base_five (by omega) h5 (by omega) hr]
    unfold digit
    rw [Nat.div_eq_of_lt (check_base_five r hr)]
  · refine ⟨3, by norm_num, ?_⟩
    rw [← digit_mod_pow (show 3 < 4 by norm_num), ending_unit_100 ha h5 hd]
    exact check_unit_100 r hr

/-- **Theorem 5.1, `100 ∣ d`, sharpness.** Twelve digits do not suffice: for arbitrarily large
`a` divisible by 5, the last 12 digits of `2^(4 a^d + 1)` are `163574218752`. -/
theorem not_forcesZero_12 {d : ℕ} (hd : 100 ∣ d) (hd0 : d ≠ 0) : ¬ ForcesZero d 12 := by
  have h100 : 100 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hd
  rintro ⟨a0, h⟩
  obtain ⟨i, hi, hz⟩ := h (5 * (a0 + 1)) (by omega) 1 (by norm_num)
  rw [← digit_mod_pow (show i < 13 by omega),
    ending_base_five (by omega) (dvd_mul_right 5 _) (by omega) (by norm_num),
    ← digit_mod_pow hi, check_sharp_13.1] at hz
  exact check_sharp_13.2 i hi hz

/-- **Theorem 5.1, `4 ∤ d` and `5^37 ∣ d`, upper bound.** For every `a ≥ 2` and `r ≤ 3`, one
of the last 39 digits of `2^(4 a^d + r)` is zero. -/
theorem forcesZero_39 {d : ℕ} (hd4 : ¬ 4 ∣ d) (hd5 : 5 ^ 37 ∣ d) : ForcesZero d 39 := by
  obtain ⟨d', rfl⟩ := hd5
  have hd' : d' ≠ 0 := by rintro rfl; exact hd4 (by simp)
  have hk0 : d' % 4 ≠ 0 := fun h => hd4 (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _)
  refine ⟨2, fun a ha r hr => ?_⟩
  by_cases h5 : 5 ∣ a
  · refine ⟨12, by norm_num, ?_⟩
    have h12 : 12 ≤ 5 ^ 37 * d' := by
      have : 1 ≤ d' := Nat.one_le_iff_ne_zero.2 hd'
      have : 12 ≤ 5 ^ 37 := by norm_num
      nlinarith
    rw [← digit_mod_pow (show 12 < 13 by norm_num), ending_base_five (by omega) h5 h12 hr]
    unfold digit
    rw [Nat.div_eq_of_lt (check_base_five r hr)]
  · have hc := check39_eq_true
    simp only [check39, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hc
    have hc0 : a % 5 ≠ 0 := by omega
    have hcase := ((hc (a % 5) (Nat.mod_lt _ (by norm_num))).resolve_left hc0 (d' % 4)
      (Nat.mod_lt _ (by norm_num))).resolve_left hk0 r hr
    obtain ⟨i, hi, hz⟩ := (zeroBelow_iff _ _).1 hcase
    refine ⟨i, hi, ?_⟩
    rw [← digit_mod_pow hi, ending_unit_39 ha h5 hd' hr]
    exact hz

/-- **Theorem 5.1, `4 ∤ d` and `5^37 ∣ d`, sharpness.** Thirty-eight digits do not suffice:
for arbitrarily large `a` with `a^d ≡ -1 (mod 5^38)`, the last 38 digits of `2^(4 a^d)` are
zero-free. -/
theorem not_forcesZero_38 {d : ℕ} (hd4 : ¬ 4 ∣ d) (hd5 : 5 ^ 37 ∣ d) : ¬ ForcesZero d 38 := by
  obtain ⟨d', rfl⟩ := hd5
  have hd' : d' ≠ 0 := by rintro rfl; exact hd4 (by simp)
  have hk0 : d' % 4 ≠ 0 := fun h => hd4 (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _)
  rintro ⟨a0, h⟩
  -- the base: `a ≡ 2 (mod 5)` if `d' ≡ 2 (mod 4)`, and `a ≡ 4 (mod 5)` otherwise
  set c := if d' % 4 = 2 then 2 else 4 with hcdef
  have hc5 : c % 5 = c ∧ c ≠ 0 ∧ c < 5 := by rw [hcdef]; split_ifs <;> decide
  set a := 5 * (a0 + 1) + c with hadef
  have hamod : a % 5 = c := by omega
  have ha5 : ¬ 5 ∣ a := by omega
  obtain ⟨i, hi, hz⟩ := h a (by omega) 0 (by norm_num)
  rw [← digit_mod_pow (show i < 39 by omega), ending_unit_39 (by omega) ha5 hd' (by norm_num),
    hamod] at hz
  have hroot : powMod c (5 ^ 37 * (d' % 4)) (5 ^ 38) 128 = 5 ^ 38 - 1 := by
    have h4 : d' % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hlist := check_sharp_39.1
    rw [hcdef]
    split_ifs with h2
    · rw [h2]; exact hlist (2, 2) (by simp)
    · have : d' % 4 = 1 ∨ d' % 4 = 3 := by omega
      rcases this with h1 | h3
      · rw [h1]; exact hlist (4, 1) (by simp)
      · rw [h3]; exact hlist (4, 3) (by simp)
  rw [hroot, add_zero] at hz
  exact check_sharp_39.2 i hi hz

end ZeroFreePowers
