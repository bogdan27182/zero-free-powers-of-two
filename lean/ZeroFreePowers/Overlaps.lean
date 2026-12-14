import ZeroFreePowers.Realization

/-!
# Section 3.6: overlaps inside a single power

* **Periodic endings.** Let `V` be a `j`-digit word prime to 5 and `W` the `s`-digit word obtained
  by repeating `V` from the units upward and truncating. Then `W` ends arbitrarily large powers
  of two exactly when `2^s ∣ V` (`repWord_occurs_iff`). No power ends in four complete copies of
  a block (`no_four_copies`), and the 26-digit word `2^86` repeats through 86 trailing places
  but not through 87 (`two_pow_86_repeats`).
* **Interior blocks.** If two `k`-digit blocks of `2^n` at offsets `i < j` (with `n ≥ j + k`)
  agree modulo `2^k`, then `2^k < 5^j` (`interior_blocks_bound`). For the least such `j`, the
  blocks at offsets `0` and `j` coincide in arbitrarily large powers (`interior_blocks_attained`).
-/

namespace ZeroFreePowers

/-! ### Repeated words -/

/-- `c` copies of the word `V` of width `j`, from the units upward. -/
def rep (j V : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => V + 10 ^ j * rep j V c

/-- The `s`-digit word obtained by repeating `V` (width `j`) and truncating. -/
def repWord (j V s : ℕ) : ℕ := rep j V s % 10 ^ s

lemma rep_succ_eq (j V c : ℕ) : rep j V (c + 1) = rep j V c + V * 10 ^ (j * c) := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    conv_rhs => rw [show rep j V (c + 1) = V + 10 ^ j * rep j V c from rfl]
    rw [show rep j V (c + 1 + 1) = V + 10 ^ j * rep j V (c + 1) from rfl, ih,
      show j * (c + 1) = j + j * c by ring, pow_add]
    ring

lemma rep_identity (j V c : ℕ) : (10 ^ j - 1) * rep j V c + V = V * 10 ^ (j * c) := by
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = 10 ^ j := ⟨10 ^ j - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))⟩
  rw [← hB, Nat.add_sub_cancel]
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    rw [rep_succ_eq, show j * (c + 1) = j * c + j by ring, pow_add, ← hB]
    nlinarith [ih]

/-- `(10^j - 1) W + V ≡ 0 (mod 10^s)`: the defining congruence of the repeated word. -/
lemma repWord_congr {j V s : ℕ} (hj : 1 ≤ j) : (10 ^ j - 1) * repWord j V s + V ≡ 0 [MOD 10 ^ s] := by
  have h1 : (10 ^ j - 1) * repWord j V s + V ≡ (10 ^ j - 1) * rep j V s + V [MOD 10 ^ s] :=
    ((Nat.mod_modEq _ _).mul_left _).add_right _
  refine h1.trans ?_
  rw [rep_identity]
  exact Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow 10 (by nlinarith)) _)

lemma ten_pow_sub_one_coprime_two_pow {j s : ℕ} (hj : 1 ≤ j) : Nat.Coprime (10 ^ j - 1) (2 ^ s) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  have : 10 ^ j % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow (by norm_num) (by omega))
  have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- The 2-adic part: `2^s ∣ W ↔ 2^s ∣ V`. -/
lemma two_pow_dvd_repWord_iff {j V s : ℕ} (hj : 1 ≤ j) : 2 ^ s ∣ repWord j V s ↔ 2 ^ s ∣ V := by
  have hc : 2 ^ s ∣ (10 ^ j - 1) * repWord j V s + V :=
    (Nat.modEq_zero_iff_dvd.1 ((repWord_congr hj).of_dvd (pow_dvd_pow_of_dvd (by norm_num) s)))
  constructor
  · intro h
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left h _)).1 hc
  · intro h
    have := (Nat.dvd_add_left h).1 hc
    exact (ten_pow_sub_one_coprime_two_pow hj).symm.dvd_of_dvd_mul_left this

/-- **Periodic endings.** For `V` prime to 5, the repeated word of length `s` ends arbitrarily
large powers of two exactly when `2^s ∣ V`. -/
theorem repWord_occurs_iff {j s V : ℕ} (hj : 1 ≤ j) (hV5 : ¬ 5 ∣ V) :
    (∀ N0, ∃ N, N0 ≤ N ∧ 2 ^ N % 10 ^ s = repWord j V s) ↔ 2 ^ s ∣ V := by
  constructor
  · intro h
    obtain ⟨N, hN, hW⟩ := h s
    rw [← two_pow_dvd_repWord_iff hj, ← hW]
    exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) s)).2 (pow_dvd_pow 2 hN)
  · intro h N0
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨N0, le_rfl, by simp [repWord, Nat.mod_one]⟩
    · refine exists_two_pow_mod_eq N0 hs (Nat.mod_lt _ (by positivity))
        ((two_pow_dvd_repWord_iff hj).2 h) fun h5 => hV5 ?_
      -- modulo 5: `(10^j - 1) W + V ≡ 0` and `10^j - 1 ≡ 4`
      have hc := (repWord_congr (V := V) (s := s) hj).of_dvd (pow_dvd_pow_of_dvd (by norm_num : 5 ∣ 10) s)
      have hc5 := hc.of_dvd (dvd_pow_self 5 (by omega : s ≠ 0))
      have := Nat.modEq_zero_iff_dvd.1 hc5
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left h5 _)).1 this

/-- **No power ends in four complete copies of a block.** -/
theorem no_four_copies {j V N : ℕ} (hj : 1 ≤ j) (hV : V < 10 ^ j) (hV5 : ¬ 5 ∣ V)
    (hlen : 10 ^ (4 * j - 1) ≤ 2 ^ N) : 2 ^ N % 10 ^ (4 * j) ≠ repWord j V (4 * j) := by
  intro hW
  have h16 : 2 ^ (4 * j) ≤ 10 ^ (4 * j - 1) := by
    rw [pow_mul, show 4 * j - 1 = 4 * (j - 1) + 3 by omega, pow_add, pow_mul]
    have : 16 ^ j = 16 * 16 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have : 16 ^ (j - 1) ≤ (10 ^ 4) ^ (j - 1) := Nat.pow_le_pow_left (by norm_num) _
    norm_num at *
    omega
  have hN : 4 * j ≤ N := (Nat.pow_le_pow_iff_right (by norm_num)).1 (h16.trans hlen)
  have hdvd : 2 ^ (4 * j) ∣ V := by
    rw [← two_pow_dvd_repWord_iff hj, ← hW]
    exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) _)).2 (pow_dvd_pow 2 hN)
  have hVpos : 0 < V := Nat.pos_of_ne_zero (by rintro rfl; exact hV5 (dvd_zero 5))
  have h1 := Nat.le_of_dvd hVpos hdvd
  have h2 : 10 ^ j < 2 ^ (4 * j) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

/-- The 26-digit word `2^86` repeats through 86 trailing places of arbitrarily large powers,
but not through 87. -/
theorem two_pow_86_repeats :
    (∀ N0, ∃ N, N0 ≤ N ∧ 2 ^ N % 10 ^ 86 = repWord 26 (2 ^ 86) 86) ∧
      ¬ (∀ N0, ∃ N, N0 ≤ N ∧ 2 ^ N % 10 ^ 87 = repWord 26 (2 ^ 86) 87) := by
  have h5 : ¬ 5 ∣ 2 ^ 86 := fun h => absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h) (by norm_num)
  refine ⟨(repWord_occurs_iff (by norm_num) h5).2 dvd_rfl, fun h => ?_⟩
  have := (repWord_occurs_iff (by norm_num) h5).1 h
  exact absurd (Nat.le_of_dvd (by positivity) this) (by
    rw [not_le]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))

/-! ### Interior blocks -/

/-- **Interior blocks.** If the `k`-digit blocks of `2^n` at offsets `i < j` agree modulo `2^k`
and `n ≥ j + k`, then `2^k < 5^j`. -/
theorem interior_blocks_bound {n i j k : ℕ} (hij : i < j) (hn : j + k ≤ n)
    (h : 2 ^ n / 10 ^ i % 10 ^ k ≡ 2 ^ n / 10 ^ j % 10 ^ k [MOD 2 ^ k]) : 2 ^ k < 5 ^ j := by
  have h2k : 2 ^ k ∣ 10 ^ k := pow_dvd_pow_of_dvd (by norm_num) k
  have hQ : 2 ^ n / 10 ^ i ≡ 2 ^ n / 10 ^ j [MOD 2 ^ k] :=
    ((Nat.mod_modEq _ _).of_dvd h2k).symm.trans (h.trans ((Nat.mod_modEq _ _).of_dvd h2k))
  -- work in `ℤ` with `d = V_j - 10^(j-i) V_i`
  set Qi := 2 ^ n / 10 ^ i
  set Qj := 2 ^ n / 10 ^ j
  set Vi := 2 ^ n % 10 ^ i
  set Vj := 2 ^ n % 10 ^ j
  have ei : (2 : ℤ) ^ n = Qi * 10 ^ i + Vi := by exact_mod_cast (Nat.div_add_mod' (2 ^ n) (10 ^ i)).symm
  have ej : (2 : ℤ) ^ n = Qj * 10 ^ j + Vj := by exact_mod_cast (Nat.div_add_mod' (2 ^ n) (10 ^ j)).symm
  obtain ⟨m, hm⟩ : (2 : ℤ) ^ k ∣ (Qi : ℤ) - Qj := by
    have := (Nat.modEq_iff_dvd.1 hQ.symm)
    push_cast at this
    exact this
  have hji : (10 : ℤ) ^ j = 10 ^ (j - i) * 10 ^ i := by rw [← pow_add]; congr 1; omega
  set d : ℤ := (Vj : ℤ) - 10 ^ (j - i) * Vi with hd
  have hdeq : d = 10 ^ j * ((Qi : ℤ) - Qj) - (10 ^ (j - i) - 1) * 2 ^ n := by
    rw [hd]
    linear_combination (-1 : ℤ) * ej + 10 ^ (j - i) * ei - (Qi : ℤ) * hji
  have hdvd : (2 : ℤ) ^ (j + k) ∣ d := by
    rw [hdeq, hm]
    apply dvd_sub
    · exact ⟨5 ^ j * m, by rw [show (10 : ℤ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; norm_num]; ring⟩
    · exact Dvd.dvd.mul_left (pow_dvd_pow 2 hn) _
  -- `d` is prime to 5, hence nonzero
  have hd5 : ¬ (5 : ℤ) ∣ d := by
    intro h5
    have hVj5 : (5 : ℤ) ∣ (Vj : ℤ) - 2 ^ n := by
      have e : (Vj : ℤ) - 2 ^ n = -((Qj : ℤ) * 10 ^ j) := by rw [ej]; ring
      rw [e, dvd_neg]
      exact Dvd.dvd.mul_left (dvd_pow (by norm_num) (by omega)) _
    have hVi5 : (5 : ℤ) ∣ 10 ^ (j - i) * Vi :=
      Dvd.dvd.mul_right (dvd_pow (by norm_num) (by omega)) _
    have : (5 : ℤ) ∣ 2 ^ n := by
      have := dvd_sub (dvd_sub h5 hVj5) (dvd_neg.2 hVi5)
      rw [hd] at this
      have e : (Vj : ℤ) - 10 ^ (j - i) * Vi - (Vj - 2 ^ n) - -(10 ^ (j - i) * Vi) = 2 ^ n := by ring
      rwa [e] at this
    have h52 : (5 : ℕ) ∣ 2 ^ n := by exact_mod_cast this
    exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h52) (by norm_num)
  have hd0 : d ≠ 0 := fun h0 => hd5 (h0 ▸ dvd_zero 5)
  -- `|d| < 10^j`
  have hVj : (Vj : ℤ) < 10 ^ j := by exact_mod_cast Nat.mod_lt _ (by positivity)
  have hVi : (Vi : ℤ) < 10 ^ i := by exact_mod_cast Nat.mod_lt _ (by positivity)
  have hViVj : (0 : ℤ) ≤ Vi ∧ (0 : ℤ) ≤ Vj := ⟨by positivity, by positivity⟩
  have habs : |d| < 10 ^ j := by
    rw [abs_lt, hd]
    have h1 : (10 : ℤ) ^ (j - i) * Vi < 10 ^ j := by
      rw [hji]; exact mul_lt_mul_of_pos_left hVi (by positivity)
    have h2 : (0 : ℤ) ≤ 10 ^ (j - i) * Vi := by positivity
    constructor <;> linarith [hViVj.2]
  have hle : (2 : ℤ) ^ (j + k) ≤ |d| :=
    Int.le_of_dvd (abs_pos.2 hd0) ((dvd_abs _ _).2 hdvd)
  have hlt : (2 : ℤ) ^ (j + k) < 10 ^ j := hle.trans_lt habs
  have hnat : 2 ^ j * 2 ^ k < 2 ^ j * 5 ^ j := by
    rw [← pow_add, two_pow_mul_five_pow]; exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_left hnat

lemma exists_five_pow_gt (k : ℕ) : ∃ j, 2 ^ k < 5 ^ j :=
  ⟨k + 1, (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)).trans_le
    (Nat.pow_le_pow_left (by norm_num) _)⟩

/-- **Interior blocks, sharpness.** For the least `j` with `2^k < 5^j`, the `k`-digit blocks at
offsets `0` and `j` coincide in arbitrarily large powers of two. -/
theorem interior_blocks_attained (k : ℕ) (N0 : ℕ) :
    ∃ n, N0 ≤ n ∧ 2 ^ n % 10 ^ k = 2 ^ n / 10 ^ Nat.find (exists_five_pow_gt k) % 10 ^ k := by
  set j := Nat.find (exists_five_pow_gt k) with hjdef
  have hjk : 2 ^ k < 5 ^ j := Nat.find_spec (exists_five_pow_gt k)
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0, pow_zero] at hjk
    have := Nat.one_le_two_pow (n := k)
    omega
  obtain ⟨V, hV⟩ : ∃ V, V = 2 ^ (j + k) := ⟨_, rfl⟩
  have hV5 : ¬ 5 ∣ V := fun h => by
    rw [hV] at h; exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h) (by norm_num)
  have hVlt : V < 10 ^ j := by
    rw [hV, pow_add, ← two_pow_mul_five_pow]; exact Nat.mul_lt_mul_of_pos_left hjk (by positivity)
  obtain ⟨n, hn, hW⟩ := (repWord_occurs_iff (s := j + k) hj1 hV5).2 (by rw [hV]) N0
  refine ⟨n, hn, ?_⟩
  unfold repWord at hW
  -- both blocks equal the last `k` digits of `j + k - 1` copies
  have hstep := rep_succ_eq j V (j + k - 1)
  rw [show j + k - 1 + 1 = j + k by omega] at hstep
  have hE : k ≤ j * (j + k - 1) := by
    have : 1 * (j + k - 1) ≤ j * (j + k - 1) := Nat.mul_le_mul_right _ hj1
    omega
  have hlow : rep j V (j + k) % 10 ^ k = rep j V (j + k - 1) % 10 ^ k := by
    obtain ⟨q, hq⟩ : 10 ^ k ∣ 10 ^ (j * (j + k - 1)) := pow_dvd_pow 10 hE
    rw [hstep, hq, show V * (10 ^ k * q) = 10 ^ k * (V * q) by ring, Nat.add_mul_mod_self_left]
  have hhigh : rep j V (j + k) / 10 ^ j = rep j V (j + k - 1) := by
    rw [show j + k = (j + k - 1) + 1 by omega, rep, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hVlt, zero_add]
    simp
  rw [← Nat.mod_mod_of_dvd (2 ^ n) (pow_dvd_pow 10 (show k ≤ j + k by omega)), hW,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (show k ≤ j + k by omega)), hlow,
    ← mod_pow_div_pow_mod (m := 2 ^ n) (n := j + k) le_rfl, hW,
    mod_pow_div_pow_mod (m := rep j V (j + k)) (n := j + k) le_rfl, hhigh]

end ZeroFreePowers
