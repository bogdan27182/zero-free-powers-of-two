import ZeroFreePowers.Realization

/-!
# Theorem 3.10: obstructions with many observations in two adjacent columns

Write `L_j` and `R_j` for the digits of `2^(N+j)` in two adjacent columns, positions `i + 1` and
`i`. For a positive multiple `h` of 4, the `h + 2` observations

  `L_0 = 5`,  `R_{3j} = 9` for `0 ≤ j < h`,  `R_{3h} = 3`

force `L_{3h+1} = 0` (`forced_zero`), and they are jointly realized by infinitely many powers
of two, in the columns `2h + 2` and `2h + 3` (`realizable`).

Let `u_j = 2^(N+j) mod 10^(i+1)` be the part of `2^(N+j)` up to and including the right column.
A doubling sends `u` to `2u mod 10^(i+1)` and adds the carry `⌊2u / 10^(i+1)⌋` to the doubled
left digit. When `R = 9`, the next three carries are `1`, so the left digit runs through the
cycle `5, 1, 3, 7`; the final `R = 3` sends the carry `0`, and `2 · 5 + 0 ≡ 0 (mod 10)`.
-/

namespace ZeroFreePowers

/-! ### Two adjacent columns under doubling -/

lemma double_low (x w : ℕ) : 2 * x % 10 ^ w = 2 * (x % 10 ^ w) % 10 ^ w := by
  simp

lemma digit_double (x i : ℕ) :
    digit (2 * x) (i + 1) = (2 * digit x (i + 1) + 2 * (x % 10 ^ (i + 1)) / 10 ^ (i + 1)) % 10 := by
  unfold digit
  have := mul_add_div_pow 2 (i + 1) x 0
  simp only [add_zero] at this
  rw [this]
  unfold carryIn
  simp only [add_zero]
  generalize x / 10 ^ (i + 1) = A
  generalize 2 * (x % 10 ^ (i + 1)) / 10 ^ (i + 1) = C
  omega

lemma digit_eq_low (x i : ℕ) : digit x i = x % 10 ^ (i + 1) / 10 ^ i := by
  unfold digit
  rw [pow_succ, Nat.mod_mul_right_div_self]

lemma div_mod_of_lt_two {v U : ℕ} (h1 : U ≤ v) (h2 : v < 2 * U) : v / U = 1 ∧ v % U = v - U := by
  have hU : 0 < U := by omega
  have hq : v / U = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hU).2 (by omega))
    · exact (Nat.le_div_iff_mul_le hU).2 (by omega)
  refine ⟨hq, ?_⟩
  have := Nat.div_add_mod v U
  rw [hq] at this
  omega

/-! ### The forced zero -/

/-- **Theorem 3.10 (forcing).** For a positive multiple `h` of 4, if `L_0 = 5`, `R_{3j} = 9`
for every `j < h`, and `R_{3h} = 3`, then `L_{3h+1} = 0`. -/
theorem forced_zero {h N i : ℕ} (hh : 4 ∣ h) (hL : digit (2 ^ N) (i + 1) = 5)
    (hR : ∀ j, j < h → digit (2 ^ (N + 3 * j)) i = 9) (hR3 : digit (2 ^ (N + 3 * h)) i = 3) :
    digit (2 ^ (N + 3 * h + 1)) (i + 1) = 0 := by
  set P := 10 ^ i with hP
  set U := 10 ^ (i + 1) with hU
  have hUP : U = 10 * P := by rw [hU, hP, pow_succ, Nat.mul_comm]
  have hPpos : 0 < P := by positivity
  set u : ℕ → ℕ := fun j => 2 ^ (N + j) % U with hu
  set c : ℕ → ℕ := fun j => 2 * u j / U with hc
  set L : ℕ → ℕ := fun j => digit (2 ^ (N + j)) (i + 1) with hLdef
  have hpow : ∀ j, 2 ^ (N + (j + 1)) = 2 * 2 ^ (N + j) := fun j => by
    rw [← add_assoc, pow_succ, Nat.mul_comm]
  have hu_lt : ∀ j, u j < U := fun j => Nat.mod_lt _ (by positivity)
  have hu_succ : ∀ j, u (j + 1) = 2 * u j % U := fun j => by
    simp only [hu]; rw [hpow, double_low]
  have hL_succ : ∀ j, L (j + 1) = (2 * L j + c j) % 10 := fun j => by
    simp only [hLdef, hc, hu]; rw [hpow, digit_double]
  have hR_eq : ∀ j, digit (2 ^ (N + j)) i = u j / P := fun j => digit_eq_low _ _
  -- a group starting with `R = 9` has carries `1, 1, 1`
  have group : ∀ j, 9 * P ≤ u j → c j = 1 ∧ c (j + 1) = 1 ∧ c (j + 2) = 1 := by
    intro j h9
    have h1 := hu_lt j
    obtain ⟨c0, m0⟩ := div_mod_of_lt_two (v := 2 * u j) (U := U) (by omega) (by omega)
    have hu1 : u (j + 1) = 2 * u j - U := by rw [hu_succ, m0]
    have h1' := hu_lt (j + 1)
    obtain ⟨c1, m1⟩ := div_mod_of_lt_two (v := 2 * u (j + 1)) (U := U) (by omega) (by omega)
    have hu2 : u (j + 2) = 2 * u (j + 1) - U := by rw [hu_succ (j + 1), m1]
    have h2' := hu_lt (j + 2)
    obtain ⟨c2, -⟩ := div_mod_of_lt_two (v := 2 * u (j + 2)) (U := U) (by omega) (by omega)
    exact ⟨c0, c1, c2⟩
  have hcarry : ∀ j, j < 3 * h → c j = 1 := by
    intro j hj
    have hj1 : j / 3 < h := by omega
    have h9 : 9 * P ≤ u (3 * (j / 3)) := by
      have := hR (j / 3) hj1
      rw [hR_eq] at this
      exact (Nat.le_div_iff_mul_le hPpos).1 (by omega)
    obtain ⟨g0, g1, g2⟩ := group (3 * (j / 3)) h9
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with r | r | r
    · rwa [show j = 3 * (j / 3) by omega]
    · rwa [show j = 3 * (j / 3) + 1 by omega]
    · rwa [show j = 3 * (j / 3) + 2 by omega]
  -- along carries `1`, the left digit runs through `5, 1, 3, 7`
  have hcyc : ∀ j, j ≤ 3 * h → L j = [5, 1, 3, 7].getD (j % 4) 0 := by
    intro j
    induction j with
    | zero => intro _; simpa [hLdef] using hL
    | succ j ih =>
      intro hj
      rw [hL_succ, ih (by omega), hcarry j (by omega), show (j + 1) % 4 = (j % 4 + 1) % 4 by omega]
      have hr : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize j % 4 = r at hr ⊢
      interval_cases r <;> rfl
  have hL3h : L (3 * h) = 5 := by
    rw [hcyc (3 * h) le_rfl]
    obtain ⟨q, hq⟩ := hh
    rw [hq, show 3 * (4 * q) % 4 = 0 by omega]
    rfl
  -- the final carry is `0`
  have hfinal : c (3 * h) = 0 := by
    have h3 := hR3
    rw [hR_eq] at h3
    have h4 : u (3 * h) < 4 * P := (Nat.div_lt_iff_lt_mul hPpos).1 (by omega)
    exact Nat.div_eq_of_lt (by omega)
  have hlast := hL_succ (3 * h)
  rw [hL3h, hfinal] at hlast
  rw [show N + 3 * h + 1 = N + (3 * h + 1) by ring]
  exact hlast

/-! ### The observations occur -/

/-- Among any five consecutive integers one is even and not divisible by 5. -/
lemma exists_even_not_five (n : ℕ) : ∃ s, s ≤ 4 ∧ (n + s) % 2 = 0 ∧ (n + s) % 5 ≠ 0 := by
  have hr := Nat.mod_lt n (show 0 < 10 by norm_num)
  obtain ⟨r, hrr, hn⟩ : ∃ r, r < 10 ∧ n % 10 = r := ⟨_, hr, rfl⟩
  interval_cases r
  · exact ⟨2, by norm_num, by omega, by omega⟩
  · exact ⟨1, by norm_num, by omega, by omega⟩
  · exact ⟨0, by norm_num, by omega, by omega⟩
  · exact ⟨1, by norm_num, by omega, by omega⟩
  · exact ⟨0, by norm_num, by omega, by omega⟩
  · exact ⟨1, by norm_num, by omega, by omega⟩
  · exact ⟨0, by norm_num, by omega, by omega⟩
  · exact ⟨1, by norm_num, by omega, by omega⟩
  · exact ⟨0, by norm_num, by omega, by omega⟩
  · exact ⟨3, by norm_num, by omega, by omega⟩

lemma five_pow_large (h : ℕ) (hh : 1 ≤ h) : 5 * (32 * 8 ^ h) < 5 ^ (2 * h + 3) := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    calc 5 * (32 * 8 ^ (h + 1)) = 8 * (5 * (32 * 8 ^ h)) := by ring
      _ < 8 * 5 ^ (2 * h + 3) := by omega
      _ ≤ 25 * 5 ^ (2 * h + 3) := by omega
      _ = 5 ^ (2 * (h + 1) + 3) := by ring

/-- **Theorem 3.10 (realizability).** For every `h ≥ 1` the observations hold, in the columns
`2h + 2` and `2h + 3`, for arbitrarily large exponents `N`. -/
theorem realizable {h : ℕ} (hh : 1 ≤ h) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ digit (2 ^ N) (2 * h + 3) = 5 ∧
      (∀ j, j < h → digit (2 ^ (N + 3 * j)) (2 * h + 2) = 9) ∧
      digit (2 ^ (N + 3 * h)) (2 * h + 2) = 3 := by
  -- opaque names, so that `omega` treats them as atoms
  obtain ⟨t, htdef⟩ : ∃ t, t = 2 * h + 3 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 5 ^ t := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * 8 ^ h := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hK32 : 32 ≤ K := by have : 1 ≤ 8 ^ h := Nat.one_le_pow _ _ (by norm_num); omega
  have hFK : 5 * K < F := by rw [hK, hF, htdef]; exact five_pow_large h hh
  have hT : 10 ^ t = 2 ^ t * F := by rw [hF]; exact (two_pow_mul_five_pow t).symm
  -- `w` even, prime to 5, with `21 F < K w < 22 F`
  obtain ⟨q, hq⟩ : ∃ q, q = 21 * F / K := ⟨_, rfl⟩
  have hdm : K * q + 21 * F % K = 21 * F := by rw [hq]; exact Nat.div_add_mod _ _
  have hmodlt := Nat.mod_lt (21 * F) hKpos
  obtain ⟨s, hs4, hs2, hs5⟩ := exists_even_not_five (q + 1)
  obtain ⟨w, hwdef⟩ : ∃ w, w = q + 1 + s := ⟨_, rfl⟩
  rw [← hwdef] at hs2 hs5
  have hKw : K * w = K * q + K + K * s := by rw [hwdef]; ring
  have hKs : K * s ≤ K * 4 := Nat.mul_le_mul_left _ hs4
  have hwlo : 21 * F < K * w := by omega
  have hwhi : K * w < 22 * F := by omega
  have hwpos : 0 < w := by omega
  have hwF : w < F := by
    by_contra hc
    have : K * F ≤ K * w := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  -- the ending `a = 5 · 10^t + 2^t (F - w)`
  obtain ⟨u, hudef⟩ : ∃ u, u = F - w := ⟨_, rfl⟩
  have hFodd : F % 2 = 1 := by rw [hF]; exact Nat.odd_iff.1 (Odd.pow (by decide))
  have hF5 : F % 5 = 0 := by rw [hF]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
  have hu2 : u % 2 = 1 := by omega
  have hu5 : u % 5 ≠ 0 := by omega
  have hulow : 2 ^ t * u < 10 ^ t := by
    rw [hT]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  obtain ⟨a, hadef⟩ : ∃ a, a = 5 * 10 ^ t + 2 ^ t * u := ⟨_, rfl⟩
  have ha : a < 10 ^ (t + 1) := by rw [pow_succ 10 t]; omega
  have h2a : 2 ^ (t + 1) ∣ a := by
    obtain ⟨e, he⟩ : 2 ∣ 5 * F + u := by omega
    refine ⟨e, ?_⟩
    rw [hadef, hT, show 5 * (2 ^ t * F) + 2 ^ t * u = 2 ^ t * (5 * F + u) by ring, he,
      pow_succ 2 t]
    ring
  have h5a : ¬ 5 ∣ a := by
    intro h5
    rw [hadef] at h5
    have : 5 ∣ 2 ^ t * u := (Nat.dvd_add_right (Dvd.dvd.mul_right (dvd_refl 5) _)).1 h5
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 this with h | h
    · exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h) (by norm_num)
    · omega
  obtain ⟨N, hN, hNa⟩ := exists_two_pow_mod_eq N0 (by omega) ha h2a h5a
  refine ⟨N, hN, ?_, ?_⟩
  · -- `L_0 = 5`
    rw [← htdef, ← digit_mod_pow (show t < t + 1 by omega), hNa, digit, hadef, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hulow]
  -- the lower part `u_j = 2^(N+j) mod U`, `U = 10^t`, starts at `U - D` with `D = 2^t w`
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ t := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (2 * h + 2) := ⟨_, rfl⟩
  have hUP : U = 10 * P := by
    rw [hU, hP, htdef, show 2 * h + 3 = (2 * h + 2) + 1 by ring, pow_succ, Nat.mul_comm]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ t * w := ⟨_, rfl⟩
  have hUD : U = 2 ^ t * u + D := by
    rw [hU, hT, hD, hudef, ← mul_add, Nat.sub_add_cancel hwF.le]
  have hDpos : 0 < D := by rw [hD]; positivity
  have hKD1 : 21 * U < K * D := by
    rw [hU, hT, hD]
    have := Nat.mul_lt_mul_of_pos_left hwlo (show 0 < 2 ^ t by positivity)
    linarith [this]
  have hKD2 : K * D < 22 * U := by
    rw [hU, hT, hD]
    have := Nat.mul_lt_mul_of_pos_left hwhi (show 0 < 2 ^ t by positivity)
    linarith [this]
  have hu0 : 2 ^ N % U = U - D := by
    rw [hU, ← Nat.mod_mod_of_dvd (2 ^ N) (pow_dvd_pow 10 (show t ≤ t + 1 by omega)), hNa,
      hadef, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hulow, ← hU]
    omega
  -- three doublings take `U - E` to `U - 8 E` while `8 E ≤ U`
  have hp : ∀ m, 2 ^ (m + 1) % U = 2 * (2 ^ m % U) % U := fun m => by
    rw [pow_succ, Nat.mul_comm, hU, double_low]
  have hstep : ∀ n E, 0 < E → 8 * E ≤ U → 2 ^ n % U = U - E → 2 ^ (n + 3) % U = U - 8 * E := by
    intro n E hE h8 hn
    have e1 : 2 ^ (n + 1) % U = U - 2 * E := by
      rw [hp, hn, (div_mod_of_lt_two (v := 2 * (U - E)) (U := U) (by omega) (by omega)).2]; omega
    have e2 : 2 ^ (n + 2) % U = U - 4 * E := by
      rw [hp, e1, (div_mod_of_lt_two (v := 2 * (U - 2 * E)) (U := U) (by omega) (by omega)).2]
      omega
    rw [hp, e2, (div_mod_of_lt_two (v := 2 * (U - 4 * E)) (U := U) (by omega) (by omega)).2]
    omega
  have h8h : ∀ j, j ≤ h → 8 ^ j * D ≤ 8 ^ h * D := fun j hj =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)
  have hKeq : K * D = 32 * (8 ^ h * D) := by rw [hK]; ring
  have horbit : ∀ j, j ≤ h → 2 ^ (N + 3 * j) % U = U - 8 ^ j * D := by
    intro j
    induction j with
    | zero => intro _; simpa using hu0
    | succ j ih =>
      intro hj
      have h1 := h8h (j + 1) hj
      rw [pow_succ] at h1
      rw [show N + 3 * (j + 1) = N + 3 * j + 3 by ring, pow_succ 8 j,
        show 8 ^ j * 8 * D = 8 * (8 ^ j * D) by ring]
      exact hstep _ _ (by positivity) (by linarith [h1]) (ih (by omega))
  refine ⟨fun j hj => ?_, ?_⟩
  · -- `R_{3j} = 9`
    rw [digit_eq_low, show 2 * h + 2 + 1 = t by omega, ← hU, horbit j hj.le, ← hP]
    have h1 : 8 * (8 ^ j * D) ≤ 8 ^ h * D := by
      have := h8h (j + 1) hj
      rw [pow_succ] at this
      linarith [this]
    have hPpos : 0 < P := by rw [hP]; positivity
    have hX : 8 ^ j * D < P := by
      have e1 : 256 * (8 ^ j * D) ≤ 32 * (8 ^ h * D) := by linarith [h1]
      have e2 : 32 * (8 ^ h * D) < 220 * P := by rw [← hKeq]; linarith [hKD2, hUP]
      by_contra hc
      push Not at hc
      linarith
    have hXpos : 0 < 8 ^ j * D := by positivity
    apply Nat.div_eq_of_lt_le <;> omega
  · -- `R_{3h} = 3`
    rw [digit_eq_low, show 2 * h + 2 + 1 = t by omega, ← hU, horbit h le_rfl, ← hP]
    apply Nat.div_eq_of_lt_le <;> omega

end ZeroFreePowers
