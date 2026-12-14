import ZeroFreePowers.Prop210Pattern
import ZeroFreePowers.MainTheorem

/-!
# Proposition 2.10: few zeros along a progression

`prop_2_10_of`: under Certificate 4 (with the constants of the paper) there is an absolute
`c > 0` and a constant `C` such that for all `a`, all `d` with `5 ∤ d` and all `X`, at most
`C X^0.91032` of the exponents `a + d t`, `t < X`, give powers `2^(a+dt)` with at most `c log X`
decimal zeros.

The exponents below `4j` (`j = 2s`) are discarded. For the others, the last `j` digits of the
power have a zero set `Z ⊆ [0, j)` with `|Z| ≤ c log X`; the count for each `Z` is bounded by
`TcountP_le`. The patterns are summed with the weights `y^|Z| / y^(c log X) ≥ 1`
(`∑_Z (y K)^|Z| = (1 + y K)^j`), with `y K = ε`. With `s ≈ 0.685015 log₅ X` both terms of the
bound for one pattern are at most `X^0.910316`, and the weights, the polynomial factor and
`(1 + ε)^j` cost `X^(3·10^-6)`.
-/

namespace ZeroFreePowers

open Finset

/-- The number of decimal zeros of `x`. -/
def zeroCount (x : ℕ) : ℕ := (Nat.digits 10 x).count 0

lemma card_filter_digit_succ (x j : ℕ) :
    ((range (j + 1)).filter (fun e => digit x e = 0)).card =
      ((range j).filter (fun e => digit (x / 10) e = 0)).card +
        (if x % 10 = 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [digit_succ]
  · rw [digit_zero]

/-- The zeros among the last `j` digits of `x ≥ 10^j` are zeros of `x`. -/
lemma zeros_below_le {x j : ℕ} (hx : 10 ^ j ≤ x) :
    ((range j).filter (fun e => digit x e = 0)).card ≤ zeroCount x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hx10 : 10 ^ j ≤ x / 10 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [pow_succ] at hx
      exact hx
    rw [card_filter_digit_succ]
    have := ih hx10
    unfold zeroCount at this ⊢
    rw [Nat.digits_def' (by norm_num) hx0, List.count_cons]
    by_cases h : x % 10 = 0
    · simp [h]
      omega
    · simp [h]
      omega

/-- The pattern of a set of positions. -/
def pZ (Z : Finset ℕ) : ℕ → Bool := fun i => decide (i ∈ Z)

lemma cnt_pZ {Z : Finset ℕ} {j : ℕ} (hZ : Z ⊆ range j) : cnt (pZ Z) j = Z.card := by
  unfold cnt cntB pZ
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, id, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨Finset.mem_range.1 (hZ h), h⟩

lemma mem_SwP_pZ {n j : ℕ} (hn : j ≤ n) :
    2 ^ n % 10 ^ j ∈ SwP (pZ ((range j).filter (fun e => digit (2 ^ n) e = 0))) j := by
  rw [mem_SwP, mem_pw]
  refine ⟨⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩, ?_⟩
  · rw [digit_mod_pow hi]
    simp [pZ, Finset.mem_filter, Finset.mem_range, hi]
  · exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) j)).2 (pow_dvd_pow 2 hn)

/-- A prescribed zero at the units digit excludes every power. -/
lemma TcountS_pZ_zero {Z : Finset ℕ} (h0 : 0 ∈ Z) {j : ℕ} (hj : 1 ≤ j) (n : ℕ → ℕ) (L : ℕ) :
    TcountS j (SwP (pZ Z) j) n L = 0 := by
  unfold TcountS
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hmem
  rw [mem_SwP, mem_pw] at hmem
  have hd := (hmem.1.2 0 (by omega)).2 (by simp [pZ, h0])
  rw [digit_mod_pow (by omega), digit_zero] at hd
  have h5 : 5 ∣ 2 ^ n i := by omega
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
  omega

/-- The constant of the bound for one pattern, for `C = 4.602`. -/
noncomputable def Kc : ℝ := 10 ^ 18 * (100 * (4602 / 1000)) ^ 2

lemma one_le_Kc : 1 ≤ Kc := by unfold Kc; norm_num

/-- **The explicit bound.** -/
theorem count_explicit (hA4 : CertAffine (4602 / 1000) ηc) {a d X s : ℕ} (hd : ¬ 5 ∣ d)
    (hs : 1 ≤ s) {H y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H)).card : ℝ) ≤
      8 * s + (y ^ H)⁻¹ * Kc * (1 + y * Kc) ^ (2 * s) * ((1 + 2 * (s : ℝ)) ^ 12 *
        (X * (lam / 5) ^ (2 * s) + (5 * ηc) ^ s)) := by
  classical
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hd
    · exact h
  have hlam := lam_pos
  have hηc : ηc = 16978 / 10000 := rfl
  set A := a + d * (8 * s) with hA
  set n : ℕ → ℕ := fun i => A + d * i with hn
  set B := (1 + 2 * (s : ℝ)) ^ 12 * (X * (lam / 5) ^ (2 * s) + (5 * ηc) ^ s) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 5 * ηc := by rw [hηc]; norm_num
    positivity
  have hn8 : ∀ i, 8 * s ≤ n i := by
    intro i
    have : 8 * s ≤ d * (8 * s) := Nat.le_mul_of_pos_left _ hd1
    simp only [hn, hA]
    omega
  -- discard the exponents below `8s`
  have h1 : ((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H)).card ≤
      8 * s + ((range X).filter (fun i => (zeroCount (2 ^ n i) : ℝ) ≤ H)).card := by
    have hsub : (range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H) ⊆
        range (8 * s) ∪ ((range X).filter
          (fun t => 8 * s ≤ t ∧ (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at ht ⊢
      by_cases h : t < 8 * s
      · exact Or.inl h
      · exact Or.inr ⟨ht.1, by omega, ht.2⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range]
    apply Nat.add_le_add_left
    apply Finset.card_le_card_of_injOn (fun t => t - 8 * s)
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht ⊢
      refine ⟨by omega, ?_⟩
      have e : n (t - 8 * s) = a + d * t := by
        show a + d * (8 * s) + d * (t - 8 * s) = a + d * t
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' ht.2.1]
      rw [e]
      exact ht.2.2
    · intro t ht t' ht' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht ht'
      simp only at h
      omega
  -- the patterns
  set PS := (range (2 * s)).powerset.filter (fun Z => (Z.card : ℝ) ≤ H) with hPS
  have h2 : ((range X).filter (fun i => (zeroCount (2 ^ n i) : ℝ) ≤ H)).card ≤
      ∑ Z ∈ PS, TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X := by
    have hsub : (range X).filter (fun i => (zeroCount (2 ^ n i) : ℝ) ≤ H) ⊆
        PS.biUnion (fun Z => (range X).filter
          (fun i => 2 ^ n i % 10 ^ (2 * s) ∈ SwP (pZ Z) (2 * s))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_biUnion]
      refine ⟨(range (2 * s)).filter (fun e => digit (2 ^ n i) e = 0), ?_, ?_⟩
      · simp only [hPS, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        have hpow : 10 ^ (2 * s) ≤ 2 ^ n i := by
          calc 10 ^ (2 * s) = 100 ^ s := by rw [pow_mul]; norm_num
            _ ≤ 256 ^ s := Nat.pow_le_pow_left (by norm_num) s
            _ = 2 ^ (8 * s) := by rw [pow_mul]; norm_num
            _ ≤ 2 ^ n i := Nat.pow_le_pow_right (by norm_num) (hn8 i)
        have := zeros_below_le hpow
        calc (((range (2 * s)).filter (fun e => digit (2 ^ n i) e = 0)).card : ℝ)
            ≤ zeroCount (2 ^ n i) := by exact_mod_cast this
          _ ≤ H := hi.2
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi.1, mem_SwP_pZ (by have := hn8 i; omega)⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- one pattern
  have hT : ∀ Z ∈ (range (2 * s)).powerset,
      (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) ≤ Kc ^ (Z.card + 1) * B := by
    intro Z hZ
    rw [Finset.mem_powerset] at hZ
    by_cases h0 : 0 ∈ Z
    · rw [TcountS_pZ_zero h0 (by omega), Nat.cast_zero]
      have := one_le_Kc
      positivity
    · have hp : pZ Z 0 = false := by simp [pZ, h0]
      have := TcountP_le hA4 (by norm_num) (by norm_num) (by rw [hηc]; norm_num)
        (by rw [hηc]; unfold lam; norm_num) (by rw [hηc]; unfold lam; norm_num) hp
        (s := s) (A := A) (dd := d) (L := X) hs (by have := hn8 0; simp only [hn] at this; omega)
        hd
      rw [cnt_pZ hZ] at this
      refine this.trans (le_of_eq ?_)
      rw [hB, Kc]
      ring
  -- the weights
  have hwt : ∀ Z ∈ PS, (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) ≤
      (y ^ H)⁻¹ * (Kc * B) * (y * Kc) ^ Z.card := by
    intro Z hZ
    simp only [hPS, Finset.mem_filter] at hZ
    have hyZ : y ^ H ≤ y ^ Z.card := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hZ.2
    have hyH : 0 < y ^ H := Real.rpow_pos_of_pos hy0 H
    have h1' : 1 ≤ (y ^ H)⁻¹ * y ^ Z.card := by
      rw [← div_eq_inv_mul, le_div_iff₀ hyH, one_mul]
      exact hyZ
    calc (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) ≤ Kc ^ (Z.card + 1) * B := hT Z hZ.1
      _ = 1 * (Kc ^ (Z.card + 1) * B) := (one_mul _).symm
      _ ≤ ((y ^ H)⁻¹ * y ^ Z.card) * (Kc ^ (Z.card + 1) * B) := by
          apply mul_le_mul_of_nonneg_right h1'
          have := one_le_Kc
          positivity
      _ = (y ^ H)⁻¹ * (Kc * B) * (y * Kc) ^ Z.card := by rw [mul_pow, pow_succ]; ring
  have hsum : ∑ Z ∈ PS, (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) ≤
      (y ^ H)⁻¹ * (Kc * B) * (1 + y * Kc) ^ (2 * s) := by
    have hKc := one_le_Kc
    have hyH : 0 < y ^ H := Real.rpow_pos_of_pos hy0 H
    calc ∑ Z ∈ PS, (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ)
        ≤ ∑ Z ∈ PS, (y ^ H)⁻¹ * (Kc * B) * (y * Kc) ^ Z.card := Finset.sum_le_sum hwt
      _ ≤ ∑ Z ∈ (range (2 * s)).powerset, (y ^ H)⁻¹ * (Kc * B) * (y * Kc) ^ Z.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun Z _ _ => by positivity)
      _ = (y ^ H)⁻¹ * (Kc * B) * ∑ Z ∈ (range (2 * s)).powerset,
            (y * Kc) ^ Z.card * 1 ^ ((range (2 * s)).card - Z.card) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Z _
          rw [one_pow, mul_one]
      _ = (y ^ H)⁻¹ * (Kc * B) * (1 + y * Kc) ^ (2 * s) := by
          rw [Finset.sum_pow_mul_eq_add_pow, Finset.card_range, add_comm (y * Kc) 1]
  have h12 : (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H)).card : ℝ) ≤
      8 * s + ∑ Z ∈ PS, (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) := by
    have := h1.trans (Nat.add_le_add_left h2 _)
    exact_mod_cast this
  calc (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ H)).card : ℝ)
      ≤ 8 * s + ∑ Z ∈ PS, (TcountS (2 * s) (SwP (pZ Z) (2 * s)) n X : ℝ) := h12
    _ ≤ 8 * s + (y ^ H)⁻¹ * (Kc * B) * (1 + y * Kc) ^ (2 * s) := by linarith
    _ = _ := by ring

/-! ### The exponent `0.91032` -/

/-- `α^1.37003 ≤ 5^(-0.089684)`. -/
theorem prop210_alpha_check : 12279378 ^ 1370030 * 5 ^ 89684 ≤ 13643749 ^ 1370030 := by
  decide +kernel

/-- `(5η)^0.685015 ≤ 5^0.910316`. -/
theorem prop210_eta_check : 8489 ^ 685015 ≤ 5 ^ 910316 * 1000 ^ 685015 := by decide +kernel

lemma alpha_rpow_le' :
    (lam / 5) ^ ((137003 : ℝ) / 100000) ≤ (5 : ℝ) ^ (-(89684 : ℝ) / 1000000) := by
  have hα : 0 < lam / 5 := by have := lam_pos; positivity
  apply le_rpow_of_pow_le' (N := 1000000) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
    show (137003 : ℝ) / 100000 * ((1000000 : ℕ) : ℝ) = ((1370030 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast,
    show -(89684 : ℝ) / 1000000 * ((1000000 : ℕ) : ℝ) = -((89684 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, lam_div_five, div_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast prop210_alpha_check

lemma eta_rpow_le' :
    (5 * ηc) ^ ((137003 : ℝ) / 200000) ≤ (5 : ℝ) ^ ((910316 : ℝ) / 1000000) := by
  have h5η : 0 < 5 * ηc := by rw [five_ηc]; norm_num
  apply le_rpow_of_pow_le' (N := 1000000) (by norm_num)
  rw [← Real.rpow_natCast ((5 * ηc) ^ _), ← Real.rpow_mul h5η.le,
    show (137003 : ℝ) / 200000 * ((1000000 : ℕ) : ℝ) = ((685015 : ℕ) : ℝ) by push_cast; norm_num,
    show (910316 : ℝ) / 1000000 * ((1000000 : ℕ) : ℝ) = ((910316 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast, Real.rpow_natCast, five_ηc, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast prop210_eta_check

lemma weight_eq {Q Xr : ℝ} (hQ : 1 < Q) (hX : 0 < Xr) :
    ((Q⁻¹) ^ ((1 / 10 ^ 6 / Real.log Q) * Real.log Xr))⁻¹ = Xr ^ ((1 : ℝ) / 10 ^ 6) := by
  have hQ0 : 0 < Q := by linarith
  have hlog : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
  rw [Real.rpow_def_of_pos (inv_pos.2 hQ0), Real.rpow_def_of_pos hX, Real.log_inv,
    ← Real.exp_neg]
  congr 1
  field_simp

lemma one_add_pow_le_exp {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : (1 + ε) ^ n ≤ Real.exp (ε * n) := by
  calc (1 + ε) ^ n ≤ (Real.exp ε) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) n
    _ = Real.exp (ε * n) := by rw [mul_comm, Real.exp_nat_mul]

set_option maxHeartbeats 4000000 in
/-- **Proposition 2.10**, under Certificate 4. -/
theorem prop_2_10_of (hA4 : CertAffine (4602 / 1000) ηc) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ a d X : ℕ, ¬ 5 ∣ d →
      (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ c * Real.log X)).card : ℝ) ≤
        C * (X : ℝ) ^ (0.91032 : ℝ) := by
  have hKc := one_le_Kc
  set ε : ℝ := 5 / 10 ^ 7 with hε
  set Q := Kc / ε with hQdef
  have hQ1 : 1 < Q := by
    rw [hQdef, hε, lt_div_iff₀ (by norm_num)]
    linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  set c := (1 / 10 ^ 6 : ℝ) / Real.log Q with hc
  have hc0 : 0 < c := by positivity
  set y := Q⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 (by linarith)
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hQ1.le
  have hyK : y * Kc = ε := by
    rw [hy, hQdef, inv_div]
    field_simp
  have hlam := lam_pos
  set α := lam / 5 with hαdef
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hαdef, lam_div_five]; norm_num
  have h5η : 1 ≤ 5 * ηc := by rw [five_ηc]; norm_num
  set Cα := ((α ^ 2)⁻¹ : ℝ) with hCα
  set Cp := ((1 + 24 * 10 ^ 6 : ℝ) ^ 12) with hCp
  set Cf := 5 ^ 20 + 9 + Kc * Cp * (Cα + 1) with hCf
  refine ⟨c, hc0, Cf, fun a d X hd => ?_⟩
  have hCpos : 0 ≤ Kc * Cp * (Cα + 1) := by positivity
  rcases Nat.eq_zero_or_pos X with rfl | hX0
  · simp [Real.zero_rpow (by norm_num : (0.91032 : ℝ) ≠ 0)]
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX0
  have hXe : (1 : ℝ) ≤ (X : ℝ) ^ (0.91032 : ℝ) := Real.one_le_rpow hXr (by norm_num)
  rcases lt_or_ge X (5 ^ 20) with hsmall | hlarge
  · have h1 : (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤
        c * Real.log X)).card : ℝ) ≤ X := by
      have := Finset.card_filter_le (range X)
        (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ c * Real.log X)
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h2 : (X : ℝ) ≤ 5 ^ 20 := by exact_mod_cast hsmall.le
    calc _ ≤ (5 : ℝ) ^ 20 := h1.trans h2
      _ ≤ 5 ^ 20 * (X : ℝ) ^ (0.91032 : ℝ) := le_mul_of_one_le_right (by norm_num) hXe
      _ ≤ Cf * (X : ℝ) ^ (0.91032 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hCf]
          linarith
  -- the large range
  set Xr : ℝ := (X : ℝ) with hXrdef
  have hXpos : 0 < Xr := by linarith
  set L := Real.logb 5 Xr with hL
  have h5L : (5 : ℝ) ^ L = Xr := Real.rpow_logb (by norm_num) (by norm_num) hXpos
  have hL20 : 20 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    have : (5 : ℝ) ^ 20 ≤ Xr := by rw [hXrdef]; exact_mod_cast hlarge
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact this
  set τ : ℝ := 137003 / 200000 with hτ
  set s := ⌊τ * L⌋₊ with hs
  have hs1 : (s : ℝ) ≤ τ * L := Nat.floor_le (by positivity)
  have hs2 : τ * L < s + 1 := Nat.lt_floor_add_one _
  have hs_ge : 1 ≤ s := by
    have : (1 : ℝ) < s + 1 := by rw [hτ] at hs2; linarith
    exact_mod_cast (show (1 : ℝ) ≤ s by
      have : (12 : ℝ) < τ * L := by rw [hτ]; linarith
      linarith)
  have hlogX : Real.log Xr = L * Real.log 5 := by
    rw [hL, Real.logb, div_mul_cancel₀ _ (by positivity)]
  have hL_le_log : L ≤ Real.log Xr := by
    rw [hlogX]
    have := log_five_ge_one
    nlinarith
  have hbound := count_explicit hA4 (a := a) (X := X) hd hs_ge (H := c * Real.log Xr) hy0 hy1
  rw [hyK] at hbound
  -- the weight
  have hW : (y ^ (c * Real.log Xr))⁻¹ = Xr ^ ((1 : ℝ) / 10 ^ 6) := weight_eq hQ1 hXpos
  -- the factor `(1 + ε)^(2s)`
  have hE : (1 + ε) ^ (2 * s) ≤ Xr ^ ((1 : ℝ) / 10 ^ 6) := by
    refine (one_add_pow_le_exp (by positivity) (2 * s)).trans ?_
    rw [Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.2
    have hsL : (s : ℝ) ≤ Real.log Xr := by
      have : τ * L ≤ L := by
        rw [hτ]
        nlinarith
      linarith
    push_cast
    rw [hε]
    nlinarith
  -- the polynomial factor
  have hp : (1 + 2 * (s : ℝ)) ^ 12 ≤ Cp * Xr ^ ((1 : ℝ) / 10 ^ 6) := by
    have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 1 / (12 * 10 ^ 6)) (by norm_num)
    rw [← hL] at h1
    have hXε : 1 ≤ Xr ^ ((1 : ℝ) / (12 * 10 ^ 6)) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : 1 + 2 * (s : ℝ) ≤ (1 + 24 * 10 ^ 6) * Xr ^ ((1 : ℝ) / (12 * 10 ^ 6)) := by
      have : (s : ℝ) ≤ L := by
        have : τ * L ≤ L := by rw [hτ]; nlinarith
        linarith
      have h3 : 2 * L ≤ 24 * 10 ^ 6 * Xr ^ ((1 : ℝ) / (12 * 10 ^ 6)) := by
        rw [div_div_eq_mul_div, div_one] at h1
        linarith
      nlinarith
    calc (1 + 2 * (s : ℝ)) ^ 12 ≤ ((1 + 24 * 10 ^ 6) * Xr ^ ((1 : ℝ) / (12 * 10 ^ 6))) ^ 12 :=
          pow_le_pow_left₀ (by positivity) h2 12
      _ = Cp * Xr ^ ((1 : ℝ) / 10 ^ 6) := by
          rw [mul_pow, hCp, ← Real.rpow_natCast (Xr ^ _), ← Real.rpow_mul hXpos.le]
          norm_num
  -- the main term
  have hT2 : Xr * α ^ (2 * s) ≤ Cα * Xr ^ ((910316 : ℝ) / 1000000) := by
    have e1 : α ^ (2 * s) ≤ α ^ ((137003 : ℝ) / 100000 * L - 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hα0 hα1
      push_cast
      rw [hτ] at hs2
      linarith
    have e2 : α ^ ((137003 : ℝ) / 100000 * L - 2) =
        Cα * (α ^ ((137003 : ℝ) / 100000)) ^ L := by
      rw [Real.rpow_sub hα0, ← Real.rpow_mul hα0.le, hCα,
        show (α : ℝ) ^ (2 : ℝ) = α ^ (2 : ℕ) by norm_cast]
      field_simp
    have e3 : (α ^ ((137003 : ℝ) / 100000)) ^ L ≤ Xr ^ (-(89684 : ℝ) / 1000000) :=
      rpow_le_of_le_five_rpow (by positivity) alpha_rpow_le' (by linarith) h5L
    have e4 : Xr * Xr ^ (-(89684 : ℝ) / 1000000) = Xr ^ ((910316 : ℝ) / 1000000) := by
      rw [← Real.rpow_one_add' hXpos.le (by norm_num)]
      norm_num
    calc Xr * α ^ (2 * s) ≤ Xr * (Cα * Xr ^ (-(89684 : ℝ) / 1000000)) := by
          apply mul_le_mul_of_nonneg_left _ hXpos.le
          calc α ^ (2 * s) ≤ α ^ ((137003 : ℝ) / 100000 * L - 2) := e1
            _ = Cα * (α ^ ((137003 : ℝ) / 100000)) ^ L := e2
            _ ≤ Cα * Xr ^ (-(89684 : ℝ) / 1000000) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = Cα * (Xr * Xr ^ (-(89684 : ℝ) / 1000000)) := by ring
      _ = _ := by rw [e4]
  -- the error term
  have hT3 : (5 * ηc) ^ s ≤ Xr ^ ((910316 : ℝ) / 1000000) := by
    have hfa : (5 * ηc) ^ s ≤ ((5 * ηc) ^ ((137003 : ℝ) / 200000)) ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le h5η (by rw [hτ] at hs1; linarith)
    exact hfa.trans (rpow_le_of_le_five_rpow (by positivity) eta_rpow_le' (by linarith) h5L)
  -- the term `8s`
  have hT1 : 8 * (s : ℝ) ≤ 9 * Xr ^ (0.91032 : ℝ) := by
    have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 0.91032) (by norm_num)
    have h2 : (s : ℝ) ≤ L := by
      have : τ * L ≤ L := by rw [hτ]; nlinarith
      linarith
    have h3 : 0 ≤ Xr ^ (0.91032 : ℝ) := by positivity
    rw [← hL] at h1
    calc 8 * (s : ℝ) ≤ 8 * (Xr ^ (0.91032 : ℝ) / 0.91032) := by linarith
      _ ≤ 9 * Xr ^ (0.91032 : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
          nlinarith
  -- assembly
  have hXe' : (1 : ℝ) ≤ Xr ^ (0.91032 : ℝ) := hXe
  have hexpo : Xr ^ ((1 : ℝ) / 10 ^ 6) * Xr ^ ((1 : ℝ) / 10 ^ 6) * Xr ^ ((1 : ℝ) / 10 ^ 6) *
      Xr ^ ((910316 : ℝ) / 1000000) ≤ Xr ^ (0.91032 : ℝ) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hX1 : 0 ≤ Xr ^ ((1 : ℝ) / 10 ^ 6) := by positivity
  have hX9 : 0 ≤ Xr ^ ((910316 : ℝ) / 1000000) := by positivity
  have hpart : Xr * α ^ (2 * s) + (5 * ηc) ^ s ≤ (Cα + 1) * Xr ^ ((910316 : ℝ) / 1000000) := by
    linarith
  calc (((range X).filter (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ c * Real.log X)).card : ℝ)
      ≤ 8 * s + (y ^ (c * Real.log Xr))⁻¹ * Kc * (1 + ε) ^ (2 * s) *
          ((1 + 2 * (s : ℝ)) ^ 12 * (Xr * α ^ (2 * s) + (5 * ηc) ^ s)) := hbound
    _ ≤ 9 * Xr ^ (0.91032 : ℝ) + Xr ^ ((1 : ℝ) / 10 ^ 6) * Kc * Xr ^ ((1 : ℝ) / 10 ^ 6) *
          ((Cp * Xr ^ ((1 : ℝ) / 10 ^ 6)) * ((Cα + 1) * Xr ^ ((910316 : ℝ) / 1000000))) := by
        rw [hW]
        apply add_le_add hT1
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hE (by positivity)
        · exact mul_le_mul hp hpart (by positivity) (by positivity)
    _ = 9 * Xr ^ (0.91032 : ℝ) + Kc * Cp * (Cα + 1) * (Xr ^ ((1 : ℝ) / 10 ^ 6) *
          Xr ^ ((1 : ℝ) / 10 ^ 6) * Xr ^ ((1 : ℝ) / 10 ^ 6) * Xr ^ ((910316 : ℝ) / 1000000)) := by
        ring
    _ ≤ 9 * Xr ^ (0.91032 : ℝ) + Kc * Cp * (Cα + 1) * Xr ^ (0.91032 : ℝ) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hexpo hCpos)
    _ ≤ Cf * Xr ^ (0.91032 : ℝ) := by
        rw [hCf]
        nlinarith

end ZeroFreePowers
