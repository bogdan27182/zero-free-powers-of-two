import ZeroFreePowers.Multitime

/-!
# Theorem 3.10: deleting any one observation

For a positive multiple `h` of 4, the observations `L_0 = 5`, `R_{3j} = 9` (`j < h`) and
`R_{3h} = 3` force `L_{3h+1} = 0` (`forced_zero`). After deleting any one of them, infinitely
many powers satisfy all the others in the same columns `2h + 2`, `2h + 3`, and both endpoint
digits `L_{3h+1}` and `R_{3h+1}` are nonzero:

* `deletion_initial`: without `L_0 = 5` (start with `L_0 = 6`): endpoints `2, 6`;
* `deletion_final`: without `R_{3h} = 3` (end in `(21/32, 22/32)`): endpoints `1, 3`;
* `deletion_nine`: without `R_{3j₀} = 9` (the group `j₀` has carries `1, 1, 0`): endpoints
  `L_{3h+1} ≠ 0` and `6`.

The lower part `u = 2^(N+m) mod 10^t` follows `U - E ↦ U - 8E` over a group with carries
`1, 1, 1` (`retained_group`) and `U - E ↦ U - (8E - U)` over a group with carries `1, 1, 0`
(`modified_group`). Along carries `1`, `L + 1` doubles modulo 10 (`digit_stretch`).
-/

namespace ZeroFreePowers

/-! ### Choosing the start -/

lemma exists_parity_not_five (n p : ℕ) (hp : p < 2) :
    ∃ s, s ≤ 4 ∧ (n + s) % 2 = p ∧ (n + s) % 5 ≠ 0 := by
  have hr := Nat.mod_lt n (show 0 < 10 by norm_num)
  obtain ⟨r, hrr, hn⟩ : ∃ r, r < 10 ∧ n % 10 = r := ⟨_, hr, rfl⟩
  interval_cases p <;> interval_cases r <;> first
    | exact ⟨0, by norm_num, by omega, by omega⟩
    | exact ⟨1, by norm_num, by omega, by omega⟩
    | exact ⟨2, by norm_num, by omega, by omega⟩
    | exact ⟨3, by norm_num, by omega, by omega⟩

/-- A `w` of given parity, prime to 5, with `A < K w < B`, when `B - A > 5 K`. -/
lemma exists_w_in {A B K p : ℕ} (hK : 0 < K) (hgap : A + 5 * K < B) (hp : p < 2) :
    ∃ w, A < K * w ∧ K * w < B ∧ w % 2 = p ∧ w % 5 ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = A / K := ⟨_, rfl⟩
  have hdm : K * q + A % K = A := by rw [hq]; exact Nat.div_add_mod _ _
  have hml := Nat.mod_lt A hK
  obtain ⟨s, hs4, hs2, hs5⟩ := exists_parity_not_five (q + 1) p hp
  have h1 : K * (q + 1 + s) = K * q + K + K * s := by ring
  have h2 : K * s ≤ K * 4 := Nat.mul_le_mul_left _ hs4
  exact ⟨q + 1 + s, by omega, by omega, hs2, hs5⟩

/-- Arbitrarily large `N` whose digit at position `t` is `ℓ` and whose last `t` digits are
`10^t - 2^t w`. -/
lemma exists_start_digit {t ℓ w : ℕ} (N0 : ℕ) (ht : 1 ≤ t) (hℓ : ℓ < 10) (hw : w < 5 ^ t)
    (hw5 : w % 5 ≠ 0) (hpar : (5 ^ t - w) % 2 = ℓ % 2) :
    ∃ N, N0 ≤ N ∧ digit (2 ^ N) t = ℓ ∧ 2 ^ N % 10 ^ t = 10 ^ t - 2 ^ t * w := by
  obtain ⟨F, hF⟩ : ∃ F, F = 5 ^ t := ⟨_, rfl⟩
  rw [← hF] at hw hpar
  have hT : 10 ^ t = 2 ^ t * F := by rw [hF]; exact (two_pow_mul_five_pow t).symm
  have hFodd : F % 2 = 1 := by rw [hF]; exact Nat.odd_iff.1 (Odd.pow (by decide))
  have hF5 : F % 5 = 0 := by rw [hF]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
  obtain ⟨u, hu⟩ : ∃ u, u = F - w := ⟨_, rfl⟩
  rw [← hu] at hpar
  have hu5 : u % 5 ≠ 0 := by omega
  have hulow : 2 ^ t * u < 10 ^ t := by
    rw [hT]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hsum : 2 ^ t * u + 2 ^ t * w = 10 ^ t := by
    rw [hT, hu, ← mul_add, Nat.sub_add_cancel hw.le]
  obtain ⟨a, ha⟩ : ∃ a, a = ℓ * 10 ^ t + 2 ^ t * u := ⟨_, rfl⟩
  have halt : a < 10 ^ (t + 1) := by
    have : ℓ * 10 ^ t ≤ 9 * 10 ^ t := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 10 t]; omega
  have h2a : 2 ^ (t + 1) ∣ a := by
    obtain ⟨e, he⟩ : 2 ∣ ℓ * F + u := by
      have : (ℓ * F) % 2 = ℓ % 2 := by rw [Nat.mul_mod, hFodd, mul_one, Nat.mod_mod]
      omega
    refine ⟨e, ?_⟩
    rw [ha, hT, show ℓ * (2 ^ t * F) + 2 ^ t * u = 2 ^ t * (ℓ * F + u) by ring, he, pow_succ 2 t]
    ring
  have h5a : ¬ 5 ∣ a := by
    intro h5
    rw [ha, hT] at h5
    have h5' : 5 ∣ 2 ^ t * u := by
      have : 5 ∣ ℓ * (2 ^ t * F) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero hF5) _) _
      exact (Nat.dvd_add_right this).1 h5
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h5' with h | h
    · exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h) (by norm_num)
    · omega
  obtain ⟨N, hN, hNa⟩ := exists_two_pow_mod_eq N0 (by omega) halt h2a h5a
  refine ⟨N, hN, ?_, ?_⟩
  · rw [← digit_mod_pow (show t < t + 1 by omega), hNa, digit, ha, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hulow, zero_add,
      Nat.mod_eq_of_lt hℓ]
  · rw [← Nat.mod_mod_of_dvd (2 ^ N) (pow_dvd_pow 10 (show t ≤ t + 1 by omega)), hNa, ha,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hulow]
    omega

/-! ### The orbit of the lower part -/

/-- The carry passed to the left column when `2^m` is doubled, for the modulus `U`. -/
def carryU (U m : ℕ) : ℕ := 2 * (2 ^ m % U) / U

lemma pow_succ_mod (U m : ℕ) : 2 ^ (m + 1) % U = 2 * (2 ^ m % U) % U := by
  rw [pow_succ, Nat.mul_comm, Nat.mul_mod_mod]

/-- A group with carries `1, 1, 1`: `U - E ↦ U - 8 E`. -/
lemma retained_group {U n E : ℕ} (hE : 0 < E) (h8 : 8 * E ≤ U) (hn : 2 ^ n % U = U - E) :
    2 ^ (n + 3) % U = U - 8 * E ∧ carryU U n = 1 ∧ carryU U (n + 1) = 1 ∧
      carryU U (n + 2) = 1 := by
  have d0 := div_mod_of_lt_two (v := 2 * (U - E)) (U := U) (by omega) (by omega)
  have e1 : 2 ^ (n + 1) % U = U - 2 * E := by rw [pow_succ_mod, hn, d0.2]; omega
  have d1 := div_mod_of_lt_two (v := 2 * (U - 2 * E)) (U := U) (by omega) (by omega)
  have e2 : 2 ^ (n + 2) % U = U - 4 * E := by
    rw [show n + 2 = n + 1 + 1 by ring, pow_succ_mod, e1, d1.2]; omega
  have d2 := div_mod_of_lt_two (v := 2 * (U - 4 * E)) (U := U) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show n + 3 = n + 2 + 1 by ring, pow_succ_mod, e2, d2.2]; omega
  · unfold carryU; rw [hn]; exact d0.1
  · unfold carryU; rw [e1]; exact d1.1
  · unfold carryU; rw [e2]; exact d2.1

/-- A group with carries `1, 1, 0`: `U - E ↦ U - (8 E - U)`, when `U < 8 E < 2 U`. -/
lemma modified_group {U n E : ℕ} (h1 : U < 8 * E) (h2 : 8 * E < 2 * U)
    (hn : 2 ^ n % U = U - E) :
    2 ^ (n + 3) % U = U - (8 * E - U) ∧ carryU U n = 1 ∧ carryU U (n + 1) = 1 ∧
      carryU U (n + 2) = 0 := by
  have d0 := div_mod_of_lt_two (v := 2 * (U - E)) (U := U) (by omega) (by omega)
  have e1 : 2 ^ (n + 1) % U = U - 2 * E := by rw [pow_succ_mod, hn, d0.2]; omega
  have d1 := div_mod_of_lt_two (v := 2 * (U - 2 * E)) (U := U) (by omega) (by omega)
  have e2 : 2 ^ (n + 2) % U = U - 4 * E := by
    rw [show n + 2 = n + 1 + 1 by ring, pow_succ_mod, e1, d1.2]; omega
  have hlt : 2 * (U - 4 * E) < U := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show n + 3 = n + 2 + 1 by ring, pow_succ_mod, e2, Nat.mod_eq_of_lt hlt]; omega
  · unfold carryU; rw [hn]; exact d0.1
  · unfold carryU; rw [e1]; exact d1.1
  · unfold carryU; rw [e2]; exact Nat.div_eq_of_lt hlt

/-- `j` groups with carries `1, 1, 1`. -/
lemma retained_iter {U n E : ℕ} (hE : 0 < E) (hn : 2 ^ n % U = U - E) :
    ∀ j, (∀ j', j' < j → 8 * (8 ^ j' * E) ≤ U) →
      2 ^ (n + 3 * j) % U = U - 8 ^ j * E ∧ ∀ m, m < 3 * j → carryU U (n + m) = 1 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨by simpa using hn, fun m hm => absurd hm (by omega)⟩
  | succ j ih =>
    intro h8
    obtain ⟨hj, hc⟩ := ih (fun j' hj' => h8 j' (by omega))
    obtain ⟨g, c0, c1, c2⟩ := retained_group (by positivity) (h8 j (by omega)) hj
    refine ⟨?_, fun m hm => ?_⟩
    · rw [show n + 3 * (j + 1) = n + 3 * j + 3 by ring, g, pow_succ 8 j]; ring_nf
    · rcases Nat.lt_or_ge m (3 * j) with h | h
      · exact hc m h
      · rcases (by omega : m = 3 * j ∨ m = 3 * j + 1 ∨ m = 3 * j + 2) with rfl | rfl | rfl
        · simpa using c0
        · simpa [add_assoc] using c1
        · simpa [add_assoc] using c2

/-! ### The left column -/

lemma digit_succ_pow (i m : ℕ) :
    digit (2 ^ (m + 1)) (i + 1) = (2 * digit (2 ^ m) (i + 1) + carryU (10 ^ (i + 1)) m) % 10 := by
  rw [pow_succ, Nat.mul_comm, digit_double]
  rfl

/-- Along carries `1`, `L + 1` doubles modulo 10. -/
lemma digit_stretch (i a : ℕ) :
    ∀ n, (∀ m, a ≤ m → m < a + n → carryU (10 ^ (i + 1)) m = 1) →
      (digit (2 ^ (a + n)) (i + 1) + 1) % 10 = 2 ^ n * (digit (2 ^ a) (i + 1) + 1) % 10 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hc
    have h1 := ih (fun m h1 h2 => hc m h1 (by omega))
    rw [show a + (n + 1) = a + n + 1 by ring, digit_succ_pow, hc (a + n) (by omega) (by omega),
      show 2 ^ (n + 1) * (digit (2 ^ a) (i + 1) + 1) = 2 * (2 ^ n * (digit (2 ^ a) (i + 1) + 1))
        by ring]
    generalize digit (2 ^ (a + n)) (i + 1) = d at h1 ⊢
    generalize 2 ^ n * (digit (2 ^ a) (i + 1) + 1) = X at h1 ⊢
    omega

lemma two_pow_four_mul_mod_ten {k : ℕ} (hk : 1 ≤ k) : 2 ^ (4 * k) % 10 = 6 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_three_mul_mod_ten {h : ℕ} (hh4 : 4 ∣ h) (hh : 1 ≤ h) : 2 ^ (3 * h) % 10 = 6 := by
  obtain ⟨q, rfl⟩ := hh4
  rw [show 3 * (4 * q) = 4 * (3 * q) by ring]
  exact two_pow_four_mul_mod_ten (by omega)

/-! ### Common setting -/

/-- The digits of `2^(N+m)` at positions `2h + 2` (right) and `2h + 3` (left), through the lower
part `2^(N+m) mod 10^(2h+3)`. -/
lemma digit_right_eq {h x : ℕ} :
    digit x (2 * h + 2) = x % 10 ^ (2 * h + 3) / 10 ^ (2 * h + 2) := digit_eq_low _ _

lemma digit_left_succ (h m : ℕ) :
    digit (2 ^ (m + 1)) (2 * h + 3) =
      (2 * digit (2 ^ m) (2 * h + 3) + carryU (10 ^ (2 * h + 3)) m) % 10 :=
  digit_succ_pow (2 * h + 2) m

lemma digit_left_stretch (h a n : ℕ)
    (hc : ∀ m, a ≤ m → m < a + n → carryU (10 ^ (2 * h + 3)) m = 1) :
    (digit (2 ^ (a + n)) (2 * h + 3) + 1) % 10 = 2 ^ n * (digit (2 ^ a) (2 * h + 3) + 1) % 10 :=
  digit_stretch (2 * h + 2) a n hc

lemma ten_pow_succ_eq (h : ℕ) : 10 ^ (2 * h + 3) = 10 * 10 ^ (2 * h + 2) := by
  rw [show 2 * h + 3 = (2 * h + 2) + 1 by ring, pow_succ, Nat.mul_comm]

/-! ### The deletions -/

/-- **Theorem 3.10, deleting `L_0 = 5`.** With `L_0 = 6` and all other observations, the
endpoint digits are `L_{3h+1} = 2` and `R_{3h+1} = 6`. -/
theorem deletion_initial {h : ℕ} (hh4 : 4 ∣ h) (hh : 1 ≤ h) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) = 2 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) = 6 := by
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * 8 ^ h := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hFK : 5 * K < 5 ^ (2 * h + 3) := by rw [hK]; exact five_pow_large h hh
  obtain ⟨w, hwlo, hwhi, hw2, hw5⟩ := exists_w_in (A := 21 * 5 ^ (2 * h + 3))
    (B := 22 * 5 ^ (2 * h + 3)) (p := 1) hKpos (by omega) (by norm_num)
  have hwF : w < 5 ^ (2 * h + 3) := by
    by_contra hc; have : K * 5 ^ (2 * h + 3) ≤ K * w := Nat.mul_le_mul_left _ (by omega)
    have : 32 ≤ K := by have : 1 ≤ 8 ^ h := Nat.one_le_pow _ _ (by norm_num); omega
    nlinarith
  have hFodd : 5 ^ (2 * h + 3) % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  obtain ⟨N, hN, hL0, hu0⟩ := exists_start_digit (t := 2 * h + 3) (ℓ := 6) N0 (by omega) (by norm_num)
    hwF hw5 (by omega)
  -- the lower part
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ (2 * h + 3) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (2 * h + 2) := ⟨_, rfl⟩
  have hUP : U = 10 * P := by rw [hU, hP]; exact ten_pow_succ_eq h
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (2 * h + 3) * w := ⟨_, rfl⟩
  have hwpos : 0 < w := by omega
  have hDpos : 0 < D := by rw [hD]; positivity
  have hT : U = 2 ^ (2 * h + 3) * 5 ^ (2 * h + 3) := by rw [hU, two_pow_mul_five_pow]
  have hKD1 : 21 * U < K * D := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwlo (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  have hKD2 : K * D < 22 * U := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwhi (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  have hKeq : K * D = 32 * (8 ^ h * D) := by rw [hK]; ring
  rw [← hU, ← hD] at hu0
  have h8 : ∀ j', j' < h → 8 * (8 ^ j' * D) ≤ U := fun j' hj' => by
    have : 8 ^ (j' + 1) ≤ 8 ^ h := Nat.pow_le_pow_right (by norm_num) hj'
    have : 8 ^ (j' + 1) * D ≤ 8 ^ h * D := Nat.mul_le_mul_right _ this
    rw [pow_succ] at this; linarith
  have horb := fun j (hj : j ≤ h) => retained_iter hDpos hu0 j (fun j' hj' => h8 j' (by omega))
  obtain ⟨hfin, hcar⟩ := horb h le_rfl
  have hPpos : 0 < P := by rw [hP]; positivity
  refine ⟨N, hN, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [digit_right_eq, ← hU, (horb j hj.le).1, ← hP]
    have h1 : 8 * (8 ^ j * D) ≤ 8 ^ h * D := by
      have := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (show 1 ≤ 8 by norm_num)
        (show j + 1 ≤ h by omega))
      rw [pow_succ] at this; linarith
    have hX : 8 ^ j * D < P := by
      by_contra hc; push Not at hc; linarith
    have : 0 < 8 ^ j * D := by positivity
    apply Nat.div_eq_of_lt_le <;> omega
  · rw [digit_right_eq, ← hU, hfin, ← hP]
    apply Nat.div_eq_of_lt_le <;> omega
  · -- the left column: `L_{3h} = 1`, final carry `0`
    have hst := digit_left_stretch h N (3 * h) (fun m h1 h2 => by
      rw [← hU, show m = N + (m - N) by omega]; exact hcar _ (by omega))
    rw [hL0, Nat.mul_mod, two_pow_three_mul_mod_ten hh4 hh] at hst
    have hlt := digit_lt (2 ^ (N + 3 * h)) (2 * h + 3)
    have hL3h : digit (2 ^ (N + 3 * h)) (2 * h + 3) = 1 := by omega
    have hc0 : carryU (10 ^ (2 * h + 3)) (N + 3 * h) = 0 := by
      unfold carryU; rw [← hU, hfin]; exact Nat.div_eq_of_lt (by omega)
    rw [digit_left_succ, hL3h, hc0]
  · -- the right column: `2 u_{3h} < U`
    rw [digit_right_eq, ← hU, pow_succ_mod, hfin, Nat.mod_eq_of_lt (by omega), ← hP]
    apply Nat.div_eq_of_lt_le <;> omega

/-- **Theorem 3.10, deleting `R_{3h} = 3`.** With `L_0 = 5` and `R_{3j} = 9` for `j < h`, the
endpoint digits are `L_{3h+1} = 1` and `R_{3h+1} = 3`. -/
theorem deletion_final {h : ℕ} (hh4 : 4 ∣ h) (hh : 1 ≤ h) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) = 1 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) = 3 := by
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * 8 ^ h := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hFK : 5 * K < 5 ^ (2 * h + 3) := by rw [hK]; exact five_pow_large h hh
  obtain ⟨w, hwlo, hwhi, hw2, hw5⟩ := exists_w_in (A := 10 * 5 ^ (2 * h + 3))
    (B := 11 * 5 ^ (2 * h + 3)) (p := 0) hKpos (by omega) (by norm_num)
  have hwF : w < 5 ^ (2 * h + 3) := by
    by_contra hc; have : K * 5 ^ (2 * h + 3) ≤ K * w := Nat.mul_le_mul_left _ (by omega)
    have : 32 ≤ K := by have : 1 ≤ 8 ^ h := Nat.one_le_pow _ _ (by norm_num); omega
    nlinarith
  have hFodd : 5 ^ (2 * h + 3) % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  obtain ⟨N, hN, hL0, hu0⟩ := exists_start_digit (t := 2 * h + 3) (ℓ := 5) N0 (by omega) (by norm_num)
    hwF hw5 (by omega)
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ (2 * h + 3) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (2 * h + 2) := ⟨_, rfl⟩
  have hUP : U = 10 * P := by rw [hU, hP]; exact ten_pow_succ_eq h
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (2 * h + 3) * w := ⟨_, rfl⟩
  have hwpos : 0 < w := by omega
  have hDpos : 0 < D := by rw [hD]; positivity
  have hT : U = 2 ^ (2 * h + 3) * 5 ^ (2 * h + 3) := by rw [hU, two_pow_mul_five_pow]
  have hKD1 : 10 * U < K * D := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwlo (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  have hKD2 : K * D < 11 * U := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwhi (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  have hKeq : K * D = 32 * (8 ^ h * D) := by rw [hK]; ring
  rw [← hU, ← hD] at hu0
  have h8 : ∀ j', j' < h → 8 * (8 ^ j' * D) ≤ U := fun j' hj' => by
    have : 8 ^ (j' + 1) ≤ 8 ^ h := Nat.pow_le_pow_right (by norm_num) hj'
    have : 8 ^ (j' + 1) * D ≤ 8 ^ h * D := Nat.mul_le_mul_right _ this
    rw [pow_succ] at this; linarith
  have horb := fun j (hj : j ≤ h) => retained_iter hDpos hu0 j (fun j' hj' => h8 j' (by omega))
  obtain ⟨hfin, hcar⟩ := horb h le_rfl
  have hPpos : 0 < P := by rw [hP]; positivity
  refine ⟨N, hN, hL0, fun j hj => ?_, ?_, ?_⟩
  · rw [digit_right_eq, ← hU, (horb j hj.le).1, ← hP]
    have h1 : 8 * (8 ^ j * D) ≤ 8 ^ h * D := by
      have := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (show 1 ≤ 8 by norm_num)
        (show j + 1 ≤ h by omega))
      rw [pow_succ] at this; linarith
    have hX : 8 ^ j * D < P := by
      by_contra hc; push Not at hc; linarith
    have : 0 < 8 ^ j * D := by positivity
    apply Nat.div_eq_of_lt_le <;> omega
  · -- all `3h + 1` carries are `1`
    have hc1 : carryU (10 ^ (2 * h + 3)) (N + 3 * h) = 1 := by
      unfold carryU; rw [← hU, hfin]
      exact (div_mod_of_lt_two (by omega) (by omega)).1
    have hst := digit_left_stretch h N (3 * h + 1) (fun m h1 h2 => by
      rcases Nat.lt_or_ge m (N + 3 * h) with hm | hm
      · rw [← hU, show m = N + (m - N) by omega]; exact hcar _ (by omega)
      · rw [show m = N + 3 * h by omega]; exact hc1)
    rw [hL0, Nat.mul_mod, pow_succ, Nat.mul_mod (2 ^ (3 * h)), two_pow_three_mul_mod_ten hh4 hh,
      ← add_assoc] at hst
    have hlt := digit_lt (2 ^ (N + 3 * h + 1)) (2 * h + 3)
    norm_num at hst
    omega
  · rw [digit_right_eq, ← hU, pow_succ_mod, hfin,
      (div_mod_of_lt_two (v := 2 * (U - 8 ^ h * D)) (U := U) (by omega) (by omega)).2, ← hP]
    apply Nat.div_eq_of_lt_le <;> omega

/-- **Theorem 3.10, deleting `R_{3j₀} = 9`.** With `L_0 = 5`, `R_{3j} = 9` for `j < h`, `j ≠ j₀`,
and `R_{3h} = 3`, the endpoint digits are `L_{3h+1} ≠ 0` and `R_{3h+1} = 6`. -/
theorem deletion_nine {h j0 : ℕ} (hh4 : 4 ∣ h) (hh : 1 ≤ h) (hj0 : j0 < h) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → j ≠ j0 → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) ≠ 0 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) = 6 := by
  obtain ⟨k, hk⟩ : ∃ k, k = h - j0 - 1 := ⟨_, rfl⟩
  have hhk : h = j0 + 1 + k := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * 8 ^ h := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 32 * 8 ^ k := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hY32 : 32 ≤ Y := by have : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num); omega
  have hKY : K = Y * 8 ^ (j0 + 1) := by rw [hK, hY, hhk]; ring
  have hYK : 22 + Y ≤ K := by
    have : 8 ≤ 8 ^ (j0 + 1) := Nat.le_self_pow (by omega) 8
    have : Y * 8 ≤ Y * 8 ^ (j0 + 1) := Nat.mul_le_mul_left _ this
    omega
  have hFK : 5 * K < 5 ^ (2 * h + 3) := by rw [hK]; exact five_pow_large h hh
  obtain ⟨w, hwlo, hwhi, hw2, hw5⟩ := exists_w_in (A := (21 + Y) * 5 ^ (2 * h + 3))
    (B := (22 + Y) * 5 ^ (2 * h + 3)) (p := 0) hKpos (by linarith) (by norm_num)
  have hwF : w < 5 ^ (2 * h + 3) := by
    by_contra hc; have : K * 5 ^ (2 * h + 3) ≤ K * w := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.mul_le_mul_right (5 ^ (2 * h + 3)) hYK]
  have hFodd : 5 ^ (2 * h + 3) % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  obtain ⟨N, hN, hL0, hu0⟩ := exists_start_digit (t := 2 * h + 3) (ℓ := 5) N0 (by omega)
    (by norm_num) hwF hw5 (by omega)
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ (2 * h + 3) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (2 * h + 2) := ⟨_, rfl⟩
  have hUP : U = 10 * P := by rw [hU, hP]; exact ten_pow_succ_eq h
  have hPpos : 0 < P := by rw [hP]; positivity
  have hUpos : 0 < U := by rw [hU]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (2 * h + 3) * w := ⟨_, rfl⟩
  have hwpos : 0 < w := by omega
  have hDpos : 0 < D := by rw [hD]; positivity
  have hT : U = 2 ^ (2 * h + 3) * 5 ^ (2 * h + 3) := by rw [hU, two_pow_mul_five_pow]
  have hKD1 : (21 + Y) * U < K * D := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwlo (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  have hKD2 : K * D < (22 + Y) * U := by
    rw [hT, hD]; have := Nat.mul_lt_mul_of_pos_left hwhi (show 0 < 2 ^ (2 * h + 3) by positivity)
    linarith
  rw [← hU, ← hD] at hu0
  -- `X = 8^(j₀+1) D` lies in `(U, 2U)`, and `E' = X - U` satisfies `21 U < Y E' < 22 U`
  obtain ⟨X, hX⟩ : ∃ X, X = 8 ^ (j0 + 1) * D := ⟨_, rfl⟩
  have hKDX : K * D = Y * X := by rw [hKY, hX]; ring
  have hXU : U < X := by
    by_contra hc; push Not at hc
    have : Y * X ≤ Y * U := Nat.mul_le_mul_left _ hc
    linarith
  have hX2U : X < 2 * U := by
    by_contra hc; push Not at hc
    have : Y * (2 * U) ≤ Y * X := Nat.mul_le_mul_left _ hc
    have := Nat.mul_le_mul_right U hY32
    linarith
  obtain ⟨E', hE'⟩ : ∃ E', E' = X - U := ⟨_, rfl⟩
  have hE'pos : 0 < E' := by omega
  have hYE1 : 21 * U < Y * E' := by
    have : Y * E' + Y * U = Y * X := by rw [hE', ← mul_add, Nat.sub_add_cancel hXU.le]
    linarith
  have hYE2 : Y * E' < 22 * U := by
    have : Y * E' + Y * U = Y * X := by rw [hE', ← mul_add, Nat.sub_add_cancel hXU.le]
    linarith
  -- phase 1: `j₀` groups with carries `1, 1, 1`
  have hXeq : 8 * (8 ^ j0 * D) = X := by rw [hX, pow_succ]; ring
  have h8a : ∀ j', j' < j0 → 8 * (8 ^ j' * D) ≤ U := fun j' hj' => by
    have : 8 ^ (j' + 1) * D ≤ 8 ^ j0 * D :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj')
    rw [pow_succ] at this; linarith
  have horb1 := fun j (hj : j ≤ j0) =>
    retained_iter hDpos hu0 j (fun j' hj' => h8a j' (by omega))
  obtain ⟨hph1, hcar1⟩ := horb1 j0 le_rfl
  -- the modified group
  obtain ⟨hmod, c0, c1, c2⟩ := modified_group (n := N + 3 * j0) (E := 8 ^ j0 * D)
    (by rw [hXeq]; exact hXU) (by rw [hXeq]; exact hX2U) hph1
  rw [hXeq, ← hE'] at hmod
  -- phase 2: `k` groups with carries `1, 1, 1`
  have h8b : ∀ j', j' < k → 8 * (8 ^ j' * E') ≤ U := fun j' hj' => by
    have : 8 ^ (j' + 1) * E' ≤ 8 ^ k * E' :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj')
    have hYeq : Y * E' = 32 * (8 ^ k * E') := by rw [hY]; ring
    rw [pow_succ] at this; linarith
  have horb2 := fun j (hj : j ≤ k) =>
    retained_iter hE'pos hmod j (fun j' hj' => h8b j' (by omega))
  obtain ⟨hph2, hcar2⟩ := horb2 k le_rfl
  have hexpF : N + 3 * j0 + 3 + 3 * k = N + 3 * h := by omega
  rw [hexpF] at hph2
  have hYeq : Y * E' = 32 * (8 ^ k * E') := by rw [hY]; ring
  refine ⟨N, hN, hL0, fun j hj hne => ?_, ?_, ?_, ?_⟩
  · -- `R_{3j} = 9` for `j ≠ j₀`
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [digit_right_eq, ← hU, (horb1 j hlt.le).1, ← hP]
      have h1 : 8 * (8 ^ j * D) ≤ 8 ^ j0 * D := by
        have := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (show 1 ≤ 8 by norm_num)
          (show j + 1 ≤ j0 by omega))
        rw [pow_succ] at this; linarith
      have hXj : 8 ^ j * D < P := by
        by_contra hc; push Not at hc; linarith
      have : 0 < 8 ^ j * D := by positivity
      apply Nat.div_eq_of_lt_le <;> omega
    · obtain ⟨j', hj'⟩ : ∃ j', j = j0 + 1 + j' := ⟨j - j0 - 1, by omega⟩
      have hj'k : j' < k := by omega
      rw [digit_right_eq, ← hU, show N + 3 * j = N + 3 * j0 + 3 + 3 * j' by omega,
        (horb2 j' hj'k.le).1, ← hP]
      have h1 : 8 * (8 ^ j' * E') ≤ 8 ^ k * E' := by
        have := Nat.mul_le_mul_right E' (Nat.pow_le_pow_right (show 1 ≤ 8 by norm_num)
          (show j' + 1 ≤ k by omega))
        rw [pow_succ] at this; linarith
      have hXj : 8 ^ j' * E' < P := by
        by_contra hc; push Not at hc; linarith
      have : 0 < 8 ^ j' * E' := by positivity
      apply Nat.div_eq_of_lt_le <;> omega
  · -- `R_{3h} = 3`
    rw [digit_right_eq, ← hU, hph2, ← hP]
    apply Nat.div_eq_of_lt_le <;> omega
  · -- `L_{3h+1} ≠ 0`
    have hst1 := digit_left_stretch h N (3 * j0 + 2) (fun m h1 h2 => by
      rw [← hU]
      rcases Nat.lt_or_ge m (N + 3 * j0) with hm | hm
      · rw [show m = N + (m - N) by omega]; exact hcar1 _ (by omega)
      · rcases (by omega : m = N + 3 * j0 ∨ m = N + 3 * j0 + 1) with rfl | rfl
        · exact c0
        · exact c1)
    rw [hL0, show N + (3 * j0 + 2) = N + 3 * j0 + 2 by ring, show (5 : ℕ) + 1 = 6 from rfl]
      at hst1
    have hst2 := digit_left_stretch h (N + 3 * j0 + 3) (3 * k) (fun m h1 h2 => by
      rw [← hU, show m = N + 3 * j0 + 3 + (m - (N + 3 * j0 + 3)) by omega]
      exact hcar2 _ (by omega))
    rw [hexpF] at hst2
    have hB := digit_left_succ h (N + 3 * j0 + 2)
    rw [← hU, c2, add_zero, show N + 3 * j0 + 2 + 1 = N + 3 * j0 + 3 by ring] at hB
    have hfc : carryU (10 ^ (2 * h + 3)) (N + 3 * h) = 0 := by
      unfold carryU; rw [← hU, hph2]; exact Nat.div_eq_of_lt (by omega)
    have hlast := digit_left_succ h (N + 3 * h)
    rw [hfc, add_zero] at hlast
    set A := digit (2 ^ (N + 3 * j0 + 2)) (2 * h + 3) with hAdef
    set B := digit (2 ^ (N + 3 * j0 + 3)) (2 * h + 3) with hBdef
    set C := digit (2 ^ (N + 3 * h)) (2 * h + 3) with hCdef
    have e1 : B + 2 ≡ 2 * (2 ^ (3 * j0 + 2) * 6) [MOD 10] := by
      have h1 : B + 2 ≡ 2 * (A + 1) [MOD 10] := by unfold Nat.ModEq; rw [hB]; omega
      exact h1.trans ((show A + 1 ≡ 2 ^ (3 * j0 + 2) * 6 [MOD 10] from hst1).mul_left 2)
    have e2 : C + 1 + 2 ^ (3 * k) ≡ 2 ^ (3 * k) * (B + 2) [MOD 10] := by
      have h1 : C + 1 ≡ 2 ^ (3 * k) * (B + 1) [MOD 10] := hst2
      calc C + 1 + 2 ^ (3 * k) ≡ 2 ^ (3 * k) * (B + 1) + 2 ^ (3 * k) [MOD 10] := h1.add_right _
        _ = 2 ^ (3 * k) * (B + 2) := by ring
    have e3 : C + 1 + 2 ^ (3 * k) ≡ 6 * 2 ^ (3 * h) [MOD 10] := by
      refine (e2.trans (e1.mul_left _)).trans ?_
      rw [show 2 ^ (3 * k) * (2 * (2 ^ (3 * j0 + 2) * 6)) = 6 * 2 ^ (3 * h) by rw [hhk]; ring]
    have e4 : (C + 1 + 2 ^ (3 * k)) % 10 = 6 := by
      have := e3
      unfold Nat.ModEq at this
      rw [this, Nat.mul_mod, two_pow_three_mul_mod_ten hh4 hh]
    have h5 : 2 ^ (3 * k) % 5 ≠ 0 := by
      intro h0
      have : 5 ∣ 2 ^ (3 * k) := Nat.dvd_of_mod_eq_zero h0
      exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) this) (by norm_num)
    have hC10 : C < 10 := digit_lt _ _
    rw [hlast]
    generalize 2 ^ (3 * k) = T at e4 h5
    omega
  · -- `R_{3h+1} = 6`
    rw [digit_right_eq, ← hU, pow_succ_mod, hph2, Nat.mod_eq_of_lt (by omega), ← hP]
    apply Nat.div_eq_of_lt_le <;> omega

/-- **Theorem 3.10.** For a positive multiple `h` of 4, in the columns `2h + 2` (right) and
`2h + 3` (left): the observations `L_0 = 5`, `R_{3j} = 9` (`j < h`), `R_{3h} = 3` force
`L_{3h+1} = 0` in any columns; they occur in arbitrarily large powers; and after deleting any one
of them, arbitrarily large powers satisfy the others with both endpoint digits nonzero. -/
theorem theorem_3_10 {h : ℕ} (hh4 : 4 ∣ h) (hh : 1 ≤ h) :
    (∀ N i, digit (2 ^ N) (i + 1) = 5 → (∀ j, j < h → digit (2 ^ (N + 3 * j)) i = 9) →
      digit (2 ^ (N + 3 * h)) i = 3 → digit (2 ^ (N + 3 * h + 1)) (i + 1) = 0) ∧
    (∀ N0, ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3) ∧
    (∀ N0, ∃ N, N0 ≤ N ∧ (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) ≠ 0 ∧ digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) ≠ 0) ∧
    (∀ N0, ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) ≠ 0 ∧ digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) ≠ 0) ∧
    (∀ j0, j0 < h → ∀ N0, ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → j ≠ j0 → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 3) ≠ 0 ∧
      digit (2 ^ (N + 3 * h + 1)) (2 * h + 2) ≠ 0) := by
  refine ⟨fun N i hL hR hR3 => forced_zero hh4 hL hR hR3, fun N0 => realizable hh N0,
    fun N0 => ?_, fun N0 => ?_, fun j0 hj0 N0 => ?_⟩
  · obtain ⟨N, hN, h1, h2, h3, h4⟩ := deletion_initial hh4 hh N0
    exact ⟨N, hN, h1, h2, by rw [h3]; norm_num, by rw [h4]; norm_num⟩
  · obtain ⟨N, hN, h1, h2, h3, h4⟩ := deletion_final hh4 hh N0
    exact ⟨N, hN, h1, h2, by rw [h3]; norm_num, by rw [h4]; norm_num⟩
  · obtain ⟨N, hN, h1, h2, h3, h4, h5⟩ := deletion_nine hh4 hh hj0 N0
    exact ⟨N, hN, h1, h2, h3, h4, by rw [h5]; norm_num⟩

end ZeroFreePowers
