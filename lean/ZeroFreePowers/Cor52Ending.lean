import ZeroFreePowers.PolynomialInfinite
import ZeroFreePowers.Realization
import ZeroFreePowers.Period
import Mathlib.Data.ZMod.Basic

/-!
# Corollary 5.2: the prescribed ending

For a center with a zero-free starting word (Theorem 5.1), `exists_ending` produces `u₀` in the
center's class such that the last `3k + 2` digits of `2^(4u₀ + r)` have the first zero from the
right at place `k + 2` and a prescribed word `V` at places `2k + 3, …, 3k + 2`; every `u` with
`u ≡ u₀ (mod 5^(3k+1))` gives the same ending. `kOnes_of_modEq` reads `k` consecutive base-five
ones off a residue modulo `5^(4k+1)`.
-/

namespace ZeroFreePowers

/-- `x` has `k` consecutive base-five digits equal to `1`. -/
def KOnesBase5 (x k : ℕ) : Prop := ∃ i, ∀ j < k, x / 5 ^ (i + j) % 5 = 1

/-- `1 + 5 + ⋯ + 5^(m-1)`. -/
def rep5 : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + 5 * rep5 m

lemma rep5_lt : ∀ m, rep5 m < 5 ^ m
  | 0 => by simp [rep5]
  | m + 1 => by rw [rep5, pow_succ]; have := rep5_lt m; omega

lemma rep5_div : ∀ j m, rep5 (m + j) / 5 ^ j = rep5 m
  | 0, m => by simp
  | j + 1, m => by
    rw [show m + (j + 1) = (m + j) + 1 by ring, rep5, pow_succ', ← Nat.div_div_eq_div_mul,
      show (1 + 5 * rep5 (m + j)) / 5 = rep5 (m + j) by omega, rep5_div j m]

lemma rep5_digit {k j : ℕ} (hj : j < k) : rep5 k / 5 ^ j % 5 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = (m + 1) + j := ⟨k - j - 1, by omega⟩
  rw [rep5_div, rep5]
  omega

/-- `k` ones in base five from a residue modulo `5^(4k+1)`. -/
lemma kOnes_of_modEq {x u k : ℕ} (hu : u < 5 ^ (3 * k + 1))
    (h : x ≡ u + 5 ^ (3 * k + 1) * rep5 k [MOD 5 ^ (4 * k + 1)]) : KOnesBase5 x k := by
  refine ⟨3 * k + 1, fun j hj => ?_⟩
  have hlt : u + 5 ^ (3 * k + 1) * rep5 k < 5 ^ (4 * k + 1) := by
    have := rep5_lt k
    calc u + 5 ^ (3 * k + 1) * rep5 k < 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k := by omega
      _ = 5 ^ (3 * k + 1) * (rep5 k + 1) := by ring
      _ ≤ 5 ^ (3 * k + 1) * 5 ^ k := Nat.mul_le_mul_left _ this
      _ = 5 ^ (4 * k + 1) := by rw [← pow_add]; ring_nf
  -- digits below `4k + 1` depend only on the residue
  have hdig : x / 5 ^ (3 * k + 1 + j) % 5 = x % 5 ^ (4 * k + 1) / 5 ^ (3 * k + 1 + j) % 5 := by
    rw [show 5 ^ (4 * k + 1) = 5 ^ (3 * k + 1 + j) * 5 ^ (k - j) by
      rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]
  rw [hdig, h, Nat.mod_eq_of_lt hlt,
    show 5 ^ (3 * k + 1 + j) = 5 ^ (3 * k + 1) * 5 ^ j from pow_add _ _ _,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu,
    zero_add]
  exact rep5_digit hj

/-! ### The ending -/

/-- There is `M < 2^m` with `2^m ∣ M c + X`, for `c` odd. -/
lemma exists_mul_add_dvd {m c : ℕ} (hc : Nat.Coprime c (2 ^ m)) (X : ℕ) :
    ∃ M, M < 2 ^ m ∧ 2 ^ m ∣ M * c + X := by
  have hpos : 0 < 2 ^ m := by positivity
  have : NeZero (2 ^ m) := ⟨hpos.ne'⟩
  set u := ZMod.unitOfCoprime c hc
  refine ⟨((-(X : ZMod (2 ^ m))) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))).val,
    ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hu : (c : ZMod (2 ^ m)) = (u : ZMod (2 ^ m)) := by simp [u]
  rw [hu, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel]

/-- **The prescribed ending** (Corollary 5.2). -/
theorem exists_ending {r s uc k V : ℕ} (hr : r < 4) (hs1 : 1 ≤ s) (hsk : s + 1 ≤ k)
    (hV : V < 10 ^ k)
    (hbase : ∀ u, u ≡ uc [MOD 5 ^ s] → s + 1 ≤ 4 * u + r →
      ZeroFreeWord (s + 1) (2 ^ (4 * u + r) % 10 ^ (s + 1))) :
    ∃ u₀, u₀ ≡ uc [MOD 5 ^ s] ∧ 3 * k + 2 ≤ 4 * u₀ + r ∧
      (∀ i < k + 1, digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) i ≠ 0) ∧
      digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) (k + 1) = 0 ∧
      2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2) / 10 ^ (2 * k + 2) % 10 ^ k = V := by
  -- (a) a zero-free ending of width `k`
  set us := uc + 5 ^ s * (k + 10) with hus
  have hus1 : us ≡ uc [MOD 5 ^ s] := by
    unfold Nat.ModEq; rw [hus, Nat.add_mul_mod_self_left]
  have hus2 : k + 10 ≤ us := by
    have : 1 ≤ 5 ^ s := Nat.one_le_pow _ _ (by norm_num)
    rw [hus]; nlinarith
  obtain ⟨u1, hu1, hle1, hz1⟩ := exists_zero_free_ending (r := r) (u0 := us) (j0 := s + 1)
    (K := k) (by omega) (hbase us hus1 (by omega)) (by omega) (by omega)
  rw [show s + 1 - 1 = s by omega] at hu1
  -- (b) two more digits `0x`
  set n1 := 4 * u1 + r with hn1
  set b0 := block k 2 (2 ^ n1) with hb0
  set x := if b0 % 4 = 0 then 4 else b0 % 4 with hx
  have hx1 : 1 ≤ x ∧ x ≤ 4 := by rw [hx]; split_ifs <;> omega
  have hxb : x % 4 = b0 % 4 := by rw [hx]; split_ifs with h <;> omega
  obtain ⟨s', ⟨hs', hblock⟩, -⟩ := two_digits_exactly_once (m := k) (n := n1) (by omega)
    (by omega) (b := x) (by omega) hxb
  set n2 := n1 + s' * period k with hn2
  have hn2' : n2 = 4 * (u1 + s' * 5 ^ (k - 1)) + r := by rw [hn2, hn1, period]; ring
  set u2 := u1 + s' * 5 ^ (k - 1) with hu2
  have hlowk : 2 ^ n2 % 10 ^ k = 2 ^ n1 % 10 ^ k := by
    rw [two_pow_mod_eq_iff (by omega) (by omega) (by omega)]
    unfold Nat.ModEq
    rw [hn2, Nat.add_mul_mod_self_right]
  -- the ending of width `k + 2` of `2^n2`
  have hn2big : k + 2 ≤ n2 := by omega
  set low := 2 ^ n2 % 10 ^ (k + 2) with hlow
  have hlowlt : low < 10 ^ (k + 2) := Nat.mod_lt _ (by positivity)
  have hblk : low / 10 ^ k % 100 = x := by
    rw [hlow, show 10 ^ (k + 2) = 10 ^ k * 100 by rw [pow_add]; norm_num,
      Nat.mod_mul_right_div_self]
    have : block k 2 (2 ^ n2) = x := hblock
    simpa [block] using this
  have hdivlt : low / 10 ^ k < 100 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc low < 10 ^ (k + 2) := hlowlt
      _ = 100 * 10 ^ k := by rw [pow_add]; ring
  have hdivx : low / 10 ^ k = x := by rw [← hblk, Nat.mod_eq_of_lt hdivlt]
  have hlow_digits : (∀ i < k + 1, digit low i ≠ 0) ∧ digit low (k + 1) = 0 := by
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_or_ge i k with hik | hik
      · rw [hlow, digit_mod_pow (show i < k + 2 by omega), ← digit_mod_pow hik, hlowk,
          digit_mod_pow hik]
        rw [← digit_mod_pow hik]
        exact hz1.2 i hik
      · have hik' : i = k := by omega
        subst hik'
        unfold digit
        rw [hdivx]
        omega
    · unfold digit
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hdivx]
      omega
  -- (c) the top `2k` digits
  obtain ⟨l', hl'⟩ : ∃ l', low = 2 ^ (k + 2) * l' :=
    ⟨2 ^ (n2 - (k + 2)) % 5 ^ (k + 2), by rw [hlow, two_pow_mod_ten_pow hn2big]⟩
  have hl'5 : ¬ 5 ∣ l' := by
    intro h5
    have hl'def : l' = 2 ^ (n2 - (k + 2)) % 5 ^ (k + 2) := by
      have h1 := two_pow_mod_ten_pow hn2big
      rw [← hlow, hl'] at h1
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
    rw [hl'def, Nat.dvd_mod_iff (dvd_pow_self 5 (by omega))] at h5
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
    omega
  have hcop : Nat.Coprime (5 ^ (k + 2)) (2 ^ (2 * k)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨M, hM, hMdvd⟩ := exists_mul_add_dvd hcop (V * 2 ^ k * 5 ^ (2 * k + 2) + l')
  set E := V * 10 ^ (2 * k + 2) + M * 10 ^ (k + 2) + low with hE
  have h10 : ∀ n, 10 ^ n = 2 ^ n * 5 ^ n := fun n => by rw [← mul_pow]; norm_num
  have hEeq : E = 2 ^ (k + 2) * (M * 5 ^ (k + 2) + (V * 2 ^ k * 5 ^ (2 * k + 2) + l')) := by
    rw [hE, hl', h10, h10]
    ring
  have h2E : 2 ^ (3 * k + 2) ∣ E := by
    rw [hEeq, show 3 * k + 2 = (k + 2) + 2 * k by ring, pow_add]
    exact Nat.mul_dvd_mul_left _ hMdvd
  have h5low : ¬ 5 ∣ low := by
    rw [hl']
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).1 h with h | h
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h
      omega
    · exact hl'5 h
  have h5E : ¬ 5 ∣ E := by
    intro h
    apply h5low
    have h1 : 5 ∣ V * 10 ^ (2 * k + 2) + M * 10 ^ (k + 2) := by
      apply Nat.dvd_add
      · exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 5 ∣ 10) (by omega)) _
      · exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 5 ∣ 10) (by omega)) _
    exact (Nat.dvd_add_right h1).1 h
  have hM10 : M < 10 ^ k := by
    calc M < 2 ^ (2 * k) := hM
      _ = 4 ^ k := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hlowtop : M * 10 ^ (k + 2) + low < 10 ^ (2 * k + 2) := by
    calc M * 10 ^ (k + 2) + low < M * 10 ^ (k + 2) + 10 ^ (k + 2) := by omega
      _ = (M + 1) * 10 ^ (k + 2) := by ring
      _ ≤ 10 ^ k * 10 ^ (k + 2) := Nat.mul_le_mul_right _ hM10
      _ = 10 ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
  have hElt : E < 10 ^ (3 * k + 2) := by
    calc E = V * 10 ^ (2 * k + 2) + (M * 10 ^ (k + 2) + low) := by rw [hE]; ring
      _ < V * 10 ^ (2 * k + 2) + 10 ^ (2 * k + 2) := by omega
      _ = (V + 1) * 10 ^ (2 * k + 2) := by ring
      _ ≤ 10 ^ k * 10 ^ (2 * k + 2) := Nat.mul_le_mul_right _ hV
      _ = 10 ^ (3 * k + 2) := by rw [← pow_add]; ring_nf
  obtain ⟨n3, hn3, hn3E⟩ := exists_two_pow_mod_eq (n2 + 3 * k + 2) (by omega) hElt h2E h5E
  have hEre : E = low + 10 ^ (k + 2) * (V * 10 ^ k + M) := by
    rw [hE, show 2 * k + 2 = k + (k + 2) by ring, pow_add]
    ring
  have hElow : E % 10 ^ (k + 2) = low := by
    rw [hEre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlowlt]
  have hlow3 : 2 ^ n3 % 10 ^ (k + 2) = 2 ^ n2 % 10 ^ (k + 2) := by
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (show k + 2 ≤ 3 * k + 2 by omega)), hn3E, hElow]
  have hcong : n3 ≡ n2 [MOD period (k + 2)] :=
    (two_pow_mod_eq_iff (by omega) (by omega) hn2big).1 hlow3
  rw [period, show k + 2 - 1 = k + 1 by omega] at hcong
  have hmod4 : n3 % 4 = r := by
    have := Nat.ModEq.of_mul_right (5 ^ (k + 1)) hcong
    unfold Nat.ModEq at this
    rw [this, hn2']
    omega
  set u3 := n3 / 4 with hu3
  have hn3eq : n3 = 4 * u3 + r := by omega
  have hu3u2 : u3 ≡ u2 [MOD 5 ^ (k + 1)] := by
    have h := hcong
    rw [hn3eq, hn2'] at h
    exact Nat.ModEq.mul_left_cancel' (by norm_num : (4 : ℕ) ≠ 0)
      (Nat.ModEq.add_right_cancel' r h)
  have hu2u1 : u2 ≡ u1 [MOD 5 ^ s] := by
    unfold Nat.ModEq
    rw [hu2, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (Dvd.dvd.mul_left (pow_dvd_pow 5 (show s ≤ k - 1 by omega)) s'), add_zero, Nat.mod_mod]
  have hu3c : u3 ≡ uc [MOD 5 ^ s] :=
    ((hu3u2.of_dvd (pow_dvd_pow 5 (show s ≤ k + 1 by omega))).trans hu2u1).trans (hu1.trans hus1)
  refine ⟨u3, hu3c, by omega, fun i hi => ?_, ?_, ?_⟩
  · rw [← hn3eq, hn3E, ← digit_mod_pow (show i < k + 2 by omega), hElow]
    exact hlow_digits.1 i hi
  · rw [← hn3eq, hn3E, ← digit_mod_pow (show k + 1 < k + 2 by omega), hElow]
    exact hlow_digits.2
  · rw [← hn3eq, hn3E]
    rw [show E = (M * 10 ^ (k + 2) + low) + 10 ^ (2 * k + 2) * V by rw [hE]; ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlowtop, zero_add,
      Nat.mod_eq_of_lt hV]

end ZeroFreePowers
