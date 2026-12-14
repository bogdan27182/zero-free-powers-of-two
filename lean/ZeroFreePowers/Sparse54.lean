import ZeroFreePowers.SmallExceptions
import ZeroFreePowers.Period
import SparseCompute

/-!
# Proposition 5.4: finite exclusions for sparse exponents

If `n > 86` and `2^n` is zero-free, then `u = ⌊n/4⌋` has at least six nonzero base-five digits,
at least four runs of constant nonzero digits in base five, and at least three in base 25 and in
base 125 (`prop_5_4_of`).

The searches are in `SparseCompute`. This module proves that a search returning `true` excludes
every `u` within the budget (`search_sound`). The state of the search is the stable word
`W(u, r)`, the unique `x < 10^w` with `x ≡ 0 (mod 2^w)` and `x ≡ 2^r 16^u (mod 5^w)`.
-/

namespace ZeroFreePowers

open SparseCompute

/-! ### Modular exponentiation -/

theorem modPow_eq (b e m : ℕ) : modPow b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · have he : e = 2 * (e / 2) := by omega
      simp only
      rw [ih (e / 2) (by omega), ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have he : e = 2 * (e / 2) + 1 := by omega
      simp only
      rw [ih (e / 2) (by omega), ← Nat.mul_mod, ← pow_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-! ### Stable words -/

/-- The inverse of `2^w` modulo `5^w` used by the search. -/
def invW (w : ℕ) : ℕ := modPow 2 (4 * 5 ^ (w - 1) - w) (5 ^ w)

/-- The stable word `W(u, r)`. -/
def Wst (w u r : ℕ) : ℕ := 2 ^ w * (2 ^ r * invW w * 16 ^ u % 5 ^ w)

lemma invW_spec {w : ℕ} (hw : 1 ≤ w) : 2 ^ w * invW w ≡ 1 [MOD 5 ^ w] := by
  unfold invW
  rw [modPow_eq]
  have hP : 2 ^ period w ≡ 1 [MOD 5 ^ w] := (two_pow_modEq_one_iff hw).2 dvd_rfl
  have hle : w ≤ 4 * 5 ^ (w - 1) := by
    have : w - 1 < 5 ^ (w - 1) := Nat.lt_pow_self (by norm_num)
    omega
  calc 2 ^ w * (2 ^ (4 * 5 ^ (w - 1) - w) % 5 ^ w) ≡ 2 ^ w * 2 ^ (4 * 5 ^ (w - 1) - w) [MOD 5 ^ w] :=
        (Nat.mod_modEq _ _).mul_left _
    _ = 2 ^ period w := by rw [← pow_add, period]; congr 1; omega
    _ ≡ 1 [MOD 5 ^ w] := hP

lemma Wst_lt (w u r : ℕ) : Wst w u r < 10 ^ w := by
  unfold Wst
  have := Nat.mod_lt (2 ^ r * invW w * 16 ^ u) (pow_pos (by norm_num : 0 < 5) w)
  calc 2 ^ w * (2 ^ r * invW w * 16 ^ u % 5 ^ w) < 2 ^ w * 5 ^ w :=
        Nat.mul_lt_mul_of_pos_left this (by positivity)
    _ = 10 ^ w := by rw [← mul_pow]; norm_num

lemma Wst_mod_two (w u r : ℕ) : Wst w u r ≡ 0 [MOD 2 ^ w] :=
  Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)

lemma Wst_mod_five {w : ℕ} (hw : 1 ≤ w) (u r : ℕ) : Wst w u r ≡ 2 ^ r * 16 ^ u [MOD 5 ^ w] := by
  unfold Wst
  calc 2 ^ w * (2 ^ r * invW w * 16 ^ u % 5 ^ w) ≡ 2 ^ w * (2 ^ r * invW w * 16 ^ u) [MOD 5 ^ w] :=
        (Nat.mod_modEq _ _).mul_left _
    _ = (2 ^ w * invW w) * (2 ^ r * 16 ^ u) := by ring
    _ ≡ 1 * (2 ^ r * 16 ^ u) [MOD 5 ^ w] := (invW_spec hw).mul_right _
    _ = 2 ^ r * 16 ^ u := one_mul _

/-- Two words below `10^w` agreeing modulo `2^w` and `5^w` are equal. -/
lemma eq_of_mod_two_five {w x y : ℕ} (hx : x < 10 ^ w) (hy : y < 10 ^ w) (h2 : x ≡ y [MOD 2 ^ w])
    (h5 : x ≡ y [MOD 5 ^ w]) : x = y := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow w w (by norm_num))).1 ⟨h2, h5⟩
  rw [two_pow_mul_five_pow] at h
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- For `n = 4u + r ≥ w`, the last `w` digits of `2^n` form `W(u, r)`. -/
theorem two_pow_mod_eq_Wst {w u r : ℕ} (hw : 1 ≤ w) (hn : w ≤ 4 * u + r) :
    2 ^ (4 * u + r) % 10 ^ w = Wst w u r := by
  apply eq_of_mod_two_five (Nat.mod_lt _ (by positivity)) (Wst_lt w u r)
  · have h1 : 2 ^ (4 * u + r) % 10 ^ w ≡ 0 [MOD 2 ^ w] := by
      have : 2 ^ w ∣ 2 ^ (4 * u + r) % 10 ^ w :=
        (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) w)).2 (pow_dvd_pow 2 hn)
      exact Nat.modEq_zero_iff_dvd.2 this
    exact h1.trans (Wst_mod_two w u r).symm
  · have h1 : 2 ^ (4 * u + r) % 10 ^ w ≡ 2 ^ (4 * u + r) [MOD 5 ^ w] := by
      rw [show (10 : ℕ) ^ w = 2 ^ w * 5 ^ w by rw [← mul_pow]; norm_num]
      exact (Nat.mod_modEq _ _).of_mul_left _
    refine h1.trans (Nat.ModEq.trans ?_ (Wst_mod_five hw u r).symm)
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, mul_comm]

/-- Multiplying by `16^e` moves `W(u, r)` to `W(u + e, r)`. -/
theorem Wst_mul {w u r e F : ℕ} (hw : 1 ≤ w) (hF : F ≡ 16 ^ e [MOD 10 ^ w]) :
    Wst w u r * F % 10 ^ w = Wst w (u + e) r := by
  apply eq_of_mod_two_five (Nat.mod_lt _ (by positivity)) (Wst_lt w _ r)
  · have h1 : Wst w u r * F % 10 ^ w ≡ 0 [MOD 2 ^ w] := by
      have : 2 ^ w ∣ Wst w u r * F % 10 ^ w :=
        (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) w)).2
          (Dvd.dvd.mul_right (Nat.modEq_zero_iff_dvd.1 (Wst_mod_two w u r)) F)
      exact Nat.modEq_zero_iff_dvd.2 this
    exact h1.trans (Wst_mod_two w _ r).symm
  · have h10 : (10 : ℕ) ^ w = 2 ^ w * 5 ^ w := by rw [← mul_pow]; norm_num
    have hF5 : F ≡ 16 ^ e [MOD 5 ^ w] := by rw [h10] at hF; exact hF.of_mul_left _
    have h1 : Wst w u r * F % 10 ^ w ≡ Wst w u r * F [MOD 5 ^ w] := by
      rw [h10]; exact (Nat.mod_modEq _ _).of_mul_left _
    refine h1.trans (Nat.ModEq.trans ?_ (Wst_mod_five hw _ r).symm)
    calc Wst w u r * F ≡ (2 ^ r * 16 ^ u) * 16 ^ e [MOD 5 ^ w] :=
          (Wst_mod_five hw u r).mul hF5
      _ = 2 ^ r * 16 ^ (u + e) := by rw [pow_add]; ring

/-- `16^(5^m t) ≡ 1 (mod 5^(m+1))`. -/
lemma sixteen_pow_modEq {m t : ℕ} : 16 ^ (5 ^ m * t) ≡ 1 [MOD 5 ^ (1 + m)] :=
  (pow_modEq_one_iff (g := 16) (v := 1) (by norm_num) (by norm_num)
    (by norm_num [padicValNat_five_fifteen])).2 (dvd_mul_right _ _)

/-- `W(u, r)` modulo `10^(m+1)` depends only on `u mod 5^m` (for `m < w`). -/
theorem Wst_modEq {w m u u' r : ℕ} (hw : 1 ≤ w) (hm : m + 1 ≤ w) (h : u ≡ u' [MOD 5 ^ m]) :
    Wst w u r ≡ Wst w u' r [MOD 10 ^ (m + 1)] := by
  rw [show (10 : ℕ) ^ (m + 1) = 2 ^ (m + 1) * 5 ^ (m + 1) by rw [← mul_pow]; norm_num,
    ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by norm_num))]
  constructor
  · exact ((Wst_mod_two w u r).of_dvd (pow_dvd_pow 2 hm)).trans
      ((Wst_mod_two w u' r).of_dvd (pow_dvd_pow 2 hm)).symm
  · refine ((Wst_mod_five hw u r).of_dvd (pow_dvd_pow 5 hm)).trans
      (Nat.ModEq.trans ?_ ((Wst_mod_five hw u' r).of_dvd (pow_dvd_pow 5 hm)).symm)
    apply Nat.ModEq.mul_left
    wlog hle : u' ≤ u generalizing u u'
    · exact (this h.symm (by omega)).symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 h.symm
    rw [show u = u' + 5 ^ m * t by omega, pow_add 16 u' (5 ^ m * t)]
    calc 16 ^ u' * 16 ^ (5 ^ m * t) ≡ 16 ^ u' * 1 [MOD 5 ^ (m + 1)] := by
          rw [Nat.add_comm m 1]; exact sixteen_pow_modEq.mul_left _
      _ = 16 ^ u' := mul_one _

/-! ### Digit statistics -/

/-- The statistic of the next `n` base-`5^p` digits of `q`, after a digit `prev`: the number of
nonzero digits (`runs = false`) or of nonzero digits differing from the previous one
(`runs = true`, the number of runs of constant nonzero digits). -/
def statFrom (runs : Bool) (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | q, prev, n + 1 =>
    (if q % 5 ^ p ≠ 0 ∧ (runs = false ∨ q % 5 ^ p ≠ prev) then 1 else 0) +
      statFrom runs p (q / 5 ^ p) (q % 5 ^ p) n

lemma statFrom_mono (runs : Bool) (p : ℕ) : ∀ (n q prev : ℕ),
    statFrom runs p q prev n ≤ statFrom runs p q prev (n + 1)
  | 0, q, prev => by simp [statFrom]
  | n + 1, q, prev => by
    rw [statFrom, statFrom]
    have := statFrom_mono runs p n (q / 5 ^ p) (q % 5 ^ p)
    omega

lemma statFrom_le_of_le (runs : Bool) (p q prev : ℕ) {n N : ℕ} (h : n ≤ N) :
    statFrom runs p q prev n ≤ statFrom runs p q prev N := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => exact ih.trans (statFrom_mono runs p N q prev)

/-- A zero statistic forces zero digits (when no run can continue). -/
lemma mod_eq_zero_of_statFrom (runs : Bool) {p : ℕ} (hp : 1 ≤ p) : ∀ (n q prev : ℕ),
    (runs = false ∨ prev = 0) → statFrom runs p q prev n = 0 → q % 5 ^ (p * n) = 0
  | 0, q, prev, _, _ => by simp [Nat.mod_one]
  | n + 1, q, prev, hr, h => by
    rw [statFrom] at h
    have hd : q % 5 ^ p = 0 := by
      by_contra hne
      have : (if q % 5 ^ p ≠ 0 ∧ (runs = false ∨ q % 5 ^ p ≠ prev) then 1 else 0) = 1 := by
        rw [if_pos]; refine ⟨hne, ?_⟩; rcases hr with hr | hr
        · exact Or.inl hr
        · exact Or.inr (by rw [hr]; exact hne)
      omega
    have h2 : statFrom runs p (q / 5 ^ p) (q % 5 ^ p) n = 0 := by omega
    have := mod_eq_zero_of_statFrom runs hp n (q / 5 ^ p) (q % 5 ^ p) (Or.inr hd) h2
    have hq := Nat.div_add_mod q (5 ^ p)
    rw [hd, add_zero] at hq
    rw [← hq, show p * (n + 1) = p + p * n by ring, pow_add, Nat.mul_mod_mul_left, this, mul_zero]

/-! ### The search -/

lemma natAll_eq_true_iff {n : ℕ} {f : (i : ℕ) → i < n → Bool} :
    Nat.all n f = true ↔ ∀ i (h : i < n), f i h = true := by
  induction n with
  | zero => simp [Nat.all]
  | succ n ih =>
    rw [Nat.all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma natAny_eq_true_iff {n : ℕ} {f : (i : ℕ) → i < n → Bool} :
    Nat.any n f = true ↔ ∃ i, ∃ h : i < n, f i h = true := by
  induction n with
  | zero => simp [Nat.any]
  | succ n ih =>
    rw [Nat.any, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h

lemma zeroIn_iff (x lo hi : ℕ) :
    zeroIn x lo hi = true ↔ ∃ place, lo ≤ place ∧ place < hi ∧ digit x place = 0 := by
  unfold zeroIn
  constructor
  · intro h
    obtain ⟨j, hj, hjv⟩ := natAny_eq_true_iff.1 h
    exact ⟨lo + j, by omega, by omega, by simpa [digitAt, digit] using hjv⟩
  · rintro ⟨place, h1, h2, h3⟩
    exact natAny_eq_true_iff.2 ⟨place - lo, by omega, by
      rw [show lo + (place - lo) = place by omega]; simpa [digitAt, digit] using h3⟩

lemma digit_eq_of_modEq {x y m place : ℕ} (h : x ≡ y [MOD 10 ^ (m + 1)]) (hp : place ≤ m) :
    digit x place = digit y place := by
  rw [← digit_mod_pow (show place < m + 1 by omega), ← digit_mod_pow (x := y)
    (show place < m + 1 by omega)]
  unfold Nat.ModEq at h
  rw [h]

lemma Wst_eq_of_modEq {w u u' r : ℕ} (hw : 1 ≤ w) (h : u ≡ u' [MOD 5 ^ (w - 1)]) :
    Wst w u r = Wst w u' r := by
  have := Wst_modEq (r := r) hw (show w - 1 + 1 ≤ w by omega) h
  rw [show w - 1 + 1 = w by omega] at this
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt (Wst_lt w u r), Nat.mod_eq_of_lt (Wst_lt w u' r)] at this

/-- **Soundness of the search.** -/
theorem search_sound (c : SCfg) (hw : 1 ≤ c.w) (hp : 1 ≤ c.p) (hD : c.w - 1 ≤ c.p * c.D)
    (F : Array (Array ℕ))
    (hF : ∀ i d, i < c.D → d < 5 ^ c.p → (F.getD i #[]).getD d 0 ≡ 16 ^ (d * 5 ^ (c.p * i))
      [MOD 10 ^ c.w]) :
    ∀ (k i u r used prev : ℕ), i + k = c.D → u < 5 ^ (c.p * i) →
      search c F k i (Wst c.w u r) used prev = true →
      ∀ q : ℕ, used + statFrom c.runs c.p q prev k ≤ c.limit →
        ∃ place < c.w, digit (Wst c.w (u + 5 ^ (c.p * i) * q) r) place = 0 := by
  intro k
  induction k with
  | zero => intro i u r used prev _ _ h; simp [search] at h
  | succ k ih =>
    intro i u r used prev hik hu h q hq
    rw [search] at h
    split_ifs at h with hex
    · -- the budget is spent: the remaining digits vanish
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hex
      obtain ⟨hused, hr⟩ := hex
      have h0 : statFrom c.runs c.p q prev (k + 1) = 0 := by omega
      have hq0 := mod_eq_zero_of_statFrom c.runs hp (k + 1) q prev
        (by rcases hr with hr | hr; exact Or.inl hr; exact Or.inr hr) h0
      obtain ⟨place, -, hpl, hz⟩ := (zeroIn_iff _ _ _).1 h
      refine ⟨place, hpl, ?_⟩
      rw [Wst_eq_of_modEq hw (u' := u)]
      · exact hz
      · -- `u + 5^(p i) q ≡ u (mod 5^(w-1))`
        have hdvd : 5 ^ (c.w - 1) ∣ 5 ^ (c.p * i) * q := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hq0
          rw [ht, ← mul_assoc, ← pow_add]
          exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by rw [← mul_add, hik]; exact hD)) _
        exact (Nat.modEq_iff_dvd' (Nat.le_add_right u _)).2 (by simpa using hdvd) |>.symm
    · rw [natAll_eq_true_iff] at h
      rw [statFrom] at hq
      set d := q % 5 ^ c.p with hd
      set q' := q / 5 ^ c.p with hq'
      have hdlt : d < 5 ^ c.p := Nat.mod_lt _ (by positivity)
      have hqd : q = d + 5 ^ c.p * q' := (Nat.mod_add_div q (5 ^ c.p)).symm
      have hb := h d hdlt
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      set s := (if d ≠ 0 ∧ (c.runs = false ∨ d ≠ prev) then 1 else 0) with hs
      have hspent : (used + (if (d != 0 && (!c.runs || d != prev)) = true then 1 else 0)) =
          used + s := by
        congr 1
        rw [hs]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true']
      rw [hspent] at hb
      -- the new word
      have hi : i < c.D := by omega
      set u₁ := u + d * 5 ^ (c.p * i) with hu₁
      have hword' : (if d = 0 then Wst c.w u r else
          Wst c.w u r * (F.getD i #[]).getD d 0 % 10 ^ c.w) = Wst c.w u₁ r := by
        split_ifs with hd0
        · rw [hu₁, hd0, zero_mul, add_zero]
        · exact Wst_mul hw (hF i d hi hdlt)
      rw [hword'] at hb
      have hu₁lt : u₁ < 5 ^ (c.p * (i + 1)) := by
        rw [hu₁, mul_add, mul_one, pow_add]
        calc u + d * 5 ^ (c.p * i) < 5 ^ (c.p * i) + d * 5 ^ (c.p * i) := by omega
          _ = (d + 1) * 5 ^ (c.p * i) := by ring
          _ ≤ 5 ^ c.p * 5 ^ (c.p * i) := Nat.mul_le_mul_right _ hdlt
          _ = 5 ^ (c.p * i) * 5 ^ c.p := by ring
      have hsum : u + 5 ^ (c.p * i) * q = u₁ + 5 ^ (c.p * (i + 1)) * q' := by
        rw [hu₁, hqd, mul_add, mul_add, mul_one, pow_add]; ring
      rcases hb with hb | hb | hb
      · omega
      · obtain ⟨place, hp1, hp2, hz⟩ := (zeroIn_iff _ _ _).1 hb
        have hpi : c.p * (i + 1) = c.p * i + c.p := by ring
        refine ⟨place, lt_of_lt_of_le hp2 (min_le_left _ _), ?_⟩
        rw [hsum]
        -- the digits at places `≤ min (w-1) (p (i+1))` agree
        set m := min (c.w - 1) (c.p * (i + 1)) with hm
        have hmod : u₁ + 5 ^ (c.p * (i + 1)) * q' ≡ u₁ [MOD 5 ^ m] := by
          have : 5 ^ m ∣ 5 ^ (c.p * (i + 1)) * q' :=
            Dvd.dvd.mul_right (pow_dvd_pow 5 (min_le_right _ _)) _
          exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by simpa using this) |>.symm
        have := Wst_modEq (r := r) hw (show m + 1 ≤ c.w by omega) hmod
        have hpm : place ≤ m := by
          have h1 := lt_of_lt_of_le hp2 (min_le_left _ _)
          have h2 := lt_of_lt_of_le hp2 (min_le_right _ _)
          rw [hm]; omega
        rw [digit_eq_of_modEq this hpm]
        exact hz
      · have := ih (i + 1) u₁ r (used + s) d (by omega) hu₁lt hb q' (by omega)
        rwa [hsum]

/-! ### From the four searches to Proposition 5.4 -/

lemma word0_eq (w r : ℕ) : word0 w r = Wst w 0 r := by
  unfold word0 Wst invW
  rw [pow_zero, mul_one]

lemma factorTab_spec (c : SCfg) {i d : ℕ} (hi : i < c.D) (hd : d < 5 ^ c.p) :
    ((factorTab c).getD i #[]).getD d 0 ≡ 16 ^ (d * 5 ^ (c.p * i)) [MOD 10 ^ c.w] := by
  simp only [factorTab, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hi,
    hd, if_true, Option.map_some, Option.getD_some]
  unfold factor
  rw [modPow_eq]
  exact Nat.mod_modEq _ _

/-- A configuration passing `allOk` excludes every `u` within the budget. -/
theorem allOk_sound (c : SCfg) (hw : 1 ≤ c.w) (hp : 1 ≤ c.p) (hD : c.w - 1 ≤ c.p * c.D)
    (hok : allOk c = true) {r q : ℕ} (hr : r < 4)
    (hq : statFrom c.runs c.p q 0 c.D ≤ c.limit) :
    ∃ place < c.w, digit (Wst c.w q r) place = 0 := by
  unfold allOk at hok
  rw [List.all_eq_true] at hok
  have h := hok r (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rw [word0_eq] at h
  rcases h with h | h
  · refine ⟨0, hw, ?_⟩
    have := Wst_modEq (u := q) (u' := 0) (r := r) hw (m := 0) (by omega) (by simp [Nat.ModEq, Nat.mod_one])
    rw [digit_eq_of_modEq this le_rfl]
    rw [digit_zero]
    exact h
  · have := search_sound c hw hp hD (factorTab c) (fun i d hi hd => factorTab_spec c hi hd)
      c.D 0 0 r 0 0 (by omega) (by simp) h q (by simpa using hq)
    simpa using this

set_option exponentiation.threshold 2000 in
/-- **Proposition 5.4**, from the four searches. If `n > 86` and `2^n` is zero-free, then
`u = ⌊n/4⌋` has at least six nonzero base-five digits, at least four runs of constant nonzero
digits in base five, and at least three in base 25 and in base 125. -/
theorem prop_5_4_of (h1 : allOk cfgWeight5 = true) (h2 : allOk cfgRuns3 = true)
    (h3 : allOk cfgRuns2b25 = true) (h4 : allOk cfgRuns2b125 = true) {n : ℕ} (hn : 86 < n)
    (hz : NoZeroDigit (2 ^ n)) :
    6 ≤ statFrom false 1 (n / 4) 0 (n / 4 + 1) ∧ 4 ≤ statFrom true 1 (n / 4) 0 (n / 4 + 1) ∧
      3 ≤ statFrom true 2 (n / 4) 0 (n / 4 + 1) ∧ 3 ≤ statFrom true 3 (n / 4) 0 (n / 4 + 1) := by
  -- small exponents
  have hn1536 : 1536 ≤ n := by
    by_contra hlt
    push Not at hlt
    have := (zeroFree_lt_1536_iff hlt).1 hz
    simp [knownExceptions] at this
    omega
  set u := n / 4 with hu
  set r := n % 4 with hr
  have hnur : n = 4 * u + r := by omega
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  -- the last 336 digits of `2^n` are nonzero
  have hclean : ∀ place < 336, digit (Wst 336 u r) place ≠ 0 := by
    intro place hpl h0
    rw [← two_pow_mod_eq_Wst (by norm_num) (by omega), ← hnur, digit_mod_pow hpl] at h0
    have hlen : 10 ^ (place + 1) ≤ 2 ^ n := by
      calc 10 ^ (place + 1) ≤ 10 ^ 337 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (4 * 337) := ten_pow_le_two_pow le_rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact not_noZeroDigit_of_digit h0 hlen hz
  have hu384 : 384 ≤ u := by omega
  have key : ∀ c : SCfg, c.w = 336 → 1 ≤ c.p → c.w - 1 ≤ c.p * c.D → c.D ≤ u + 1 →
      allOk c = true → c.limit < statFrom c.runs c.p u 0 (u + 1) := by
    intro c hw hp hD hDu hok
    by_contra hle
    push Not at hle
    have hle' := (statFrom_le_of_le c.runs c.p u 0 hDu).trans hle
    obtain ⟨place, hpl, hz0⟩ := allOk_sound c (by omega) hp hD hok hr4 hle'
    rw [hw] at hpl hz0
    exact hclean place hpl hz0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key cfgWeight5 rfl (by decide) (by decide) (by simp [SCfg.D, cfgWeight5]; omega) h1
    exact this
  · have := key cfgRuns3 rfl (by decide) (by decide) (by simp [SCfg.D, cfgRuns3]; omega) h2
    exact this
  · have := key cfgRuns2b25 rfl (by decide) (by decide) (by simp [SCfg.D, cfgRuns2b25]; omega) h3
    exact this
  · have := key cfgRuns2b125 rfl (by decide) (by decide) (by simp [SCfg.D, cfgRuns2b125]; omega) h4
    exact this

/-! ### The parallel search computes the same value -/

lemma list_range_all_eq_nat_all (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = Nat.all n (fun i _ => f i) := by
  apply Bool.eq_iff_iff.2
  rw [List.all_eq_true, natAll_eq_true_iff]
  constructor
  · intro h i hi; exact h i (List.mem_range.2 hi)
  · intro h i hi; exact h i (List.mem_range.1 hi)

theorem searchPar_eq (c : SCfg) (F : Array (Array ℕ)) :
    ∀ k i word used prev, searchPar c F k i word used prev = search c F k i word used prev := by
  intro k
  induction k with
  | zero => intro i word used prev; simp [searchPar, search]
  | succ k ih =>
    intro i word used prev
    rw [searchPar]
    split_ifs with h1 h2
    · rw [search, if_pos h1]
    · rw [search, if_neg h1, List.all_map, list_range_all_eq_nat_all]
      congr 1
      funext d _
      simp only [Function.comp, ih]
      rfl
    · rfl

theorem allOkPar_eq (c : SCfg) : allOkPar c = allOk c := by
  unfold allOkPar allOk
  simp only [searchPar_eq]

end ZeroFreePowers
