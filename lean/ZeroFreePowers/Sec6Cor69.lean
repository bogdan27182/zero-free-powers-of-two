import ZeroFreePowers.Sec6Cor62

/-!
# Corollary 6.9 (long zero-free blocks in short powers), from Lemma 6.4

Put `w = ⌊(log₅ X)^(5/4) / 40⌋`. In any interval of `X` consecutive positive block lengths, the
number of lengths `b` for which some power of two with at most `b + w` decimal digits contains `b`
consecutive nonzero digits is `O(X exp(-c √(log X)))` (`cor_6_9`).

Such a power has at most `w` zeros; its exponents lie in one interval of at most `5X` exponents;
Corollary 6.2 (`ε = 1/4`, `d = 1`, tolerance `1/20`), summed over the ending classes, leaves
`O(X exp(-c √(log X)))` exponents with at most `w` zeros, and each accounts for at most `w + 1`
block lengths.
-/

namespace ZeroFreePowers

open Finset

/-- The number of decimal digits. -/
def numDigits (x : ℕ) : ℕ := (Nat.digits 10 x).length

/-- `x` has `b` consecutive nonzero digits. -/
def HasRun (b x : ℕ) : Prop := ∃ p, p + b ≤ numDigits x ∧ ∀ i < b, digit x (p + i) ≠ 0

/-- `w = ⌊(log₅ X)^(5/4) / 40⌋`. -/
noncomputable def wOf (X : ℕ) : ℕ := ⌊L5 X ^ ((5 : ℝ) / 4) / 40⌋₊

/-- The zeros of `x` are counted over its digit positions. -/
lemma zeroCount_eq_card (x : ℕ) :
    zeroCount x = ((range (numDigits x)).filter (fun i => digit x i = 0)).card := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [zeroCount, numDigits]
  · have hlen : numDigits x = numDigits (x / 10) + 1 := by
      unfold numDigits
      rw [Nat.digits_def' (by norm_num) hx, List.length_cons]
    rw [hlen, card_filter_digit_succ, ← ih (x / 10) (Nat.div_lt_self hx (by norm_num))]
    unfold zeroCount
    rw [Nat.digits_def' (by norm_num) hx, List.count_cons]
    by_cases h : x % 10 = 0 <;> simp [h]

lemma zeroCount_le_of_run {b x : ℕ} (h : HasRun b x) : zeroCount x + b ≤ numDigits x := by
  obtain ⟨p, hp, hrun⟩ := h
  rw [zeroCount_eq_card]
  have hsub : (range (numDigits x)).filter (fun i => digit x i = 0) ⊆
      range (numDigits x) \ Ico p (p + b) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and, not_lt]
    refine ⟨hi.1, fun hpi => ?_⟩
    by_contra hlt
    push Not at hlt
    have := hrun (i - p) (by omega)
    rw [show p + (i - p) = i by omega] at this
    exact this hi.2
  have hc := Finset.card_le_card hsub
  have hI : Ico p (p + b) ⊆ range (numDigits x) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_sdiff_of_subset hI, Finset.card_range, Nat.card_Ico] at hc
  omega

lemma run_le_numDigits {b x : ℕ} (h : HasRun b x) : b ≤ numDigits x := by
  obtain ⟨p, hp, _⟩ := h
  omega

/-- A good bulk for the digit zero gives many zeros. -/
lemma zeroCount_of_goodBulk {T x : ℕ} (hT : 1 ≤ T) (h : GoodBulk 1 (1 / 20) T x) :
    (T : ℝ) / 20 - 1 ≤ zeroCount x := by
  obtain ⟨hx, hw⟩ := h
  have h0 := hw 0 (by norm_num)
  have hTT : (T - 1 + 1 : ℕ) = T := by omega
  rw [hTT] at h0
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hcount : (T : ℝ) / 20 ≤ bulkCount 1 0 x T := by
    have := (abs_le.1 h0).1
    have h' : 1 / 20 ≤ (bulkCount 1 0 x T : ℝ) / T := by norm_num at this ⊢; linarith
    rw [le_div_iff₀ hTr] at h'
    linarith
  have hsub : bulkCount 1 0 x T ≤ ((range (T - 1)).filter (fun e => digit x e = 0)).card + 1 := by
    unfold bulkCount
    have : (range (T - 1 + 1)).filter (fun p => x / 10 ^ p % 10 ^ 1 = 0) ⊆
        insert (T - 1) ((range (T - 1)).filter (fun e => digit x e = 0)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      by_cases hpT : p = T - 1
      · left; exact hpT
      · right; refine ⟨by omega, ?_⟩; unfold digit; simpa using hp.2
    exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  have hz := zeros_below_le hx
  have : (bulkCount 1 0 x T : ℝ) ≤ zeroCount x + 1 := by exact_mod_cast hsub.trans (by omega)
  linarith

open Classical in
set_option maxHeartbeats 8000000 in
/-- **Corollary 6.9**, from Lemma 6.4 (for `κ = 1/2`). -/
theorem cor_6_9 (h64 : Lemma64 (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D →
      (((Ico D (D + X)).filter (fun b => ∃ n, numDigits (2 ^ n) ≤ b + wOf X ∧
          HasRun b (2 ^ n))).card : ℝ) ≤ C * X * Real.exp (-(c * Real.sqrt (Real.log X))) := by
  classical
  obtain ⟨c', C', hc', X₀', h62⟩ := cor_6_2 (κ := 1 / 2) (by norm_num) (by norm_num) h64
    (d := 1) le_rfl (δ := 1 / 20) (by norm_num) (by norm_num) (ε := 1 / 4) (by norm_num)
    (by norm_num)
  set Cp := max C' 0 with hCp
  set c := c' / 4 with hc
  refine ⟨c, by positivity, 5 * Cp * 2 * 6 * (4 / c') ^ 3, max X₀' ⌈(5 : ℝ) ^ (100 : ℝ)⌉₊,
    fun X hX D hD => ?_⟩
  have hX0 : X₀' ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ (100 : ℝ) ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  set L := L5 X with hLdef
  have hL100 : 100 ≤ L := by
    rw [hLdef]; unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  set w := wOf X with hw
  have hwle : (w : ℝ) ≤ L ^ ((5 : ℝ) / 4) / 40 := Nat.floor_le (by positivity)
  have hL0 : 0 < L := by linarith
  have hlogX : Real.log X = L * Real.log 5 := by
    rw [hLdef]; unfold L5; rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hlog5 : 1 ≤ Real.log 5 := log_five_ge_one
  have hlog5' : Real.log 5 ≤ 4 := by linarith [log_five_le_two]
  have hLlog : L ≤ Real.log X := by rw [hlogX]; nlinarith
  -- `w ≤ X/4`
  have hw4 : 4 * w ≤ X := by
    have h1 : L ^ ((5 : ℝ) / 4) ≤ 2 * (X : ℝ) := by
      have := logb_le_rpow_div (X := (X : ℝ)) hXpos.le (ε := 4 / 5) (by norm_num)
      change L ≤ _ at this
      have h2 : L ^ ((5 : ℝ) / 4) ≤ ((X : ℝ) ^ ((4 : ℝ) / 5) / (4 / 5)) ^ ((5 : ℝ) / 4) :=
        Real.rpow_le_rpow hL0.le this (by norm_num)
      have h3 : ((X : ℝ) ^ ((4 : ℝ) / 5) / (4 / 5)) ^ ((5 : ℝ) / 4) =
          (X : ℝ) / (4 / 5) ^ ((5 : ℝ) / 4) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXpos.le]
        norm_num
      have h4 : (1 : ℝ) ≤ (4 / 5) ^ ((5 : ℝ) / 4) * 2 := by
        have : (1 / 2 : ℝ) ≤ (4 / 5) ^ ((5 : ℝ) / 4) := by
          have h5 : (4 / 5 : ℝ) ^ (2 : ℝ) ≤ (4 / 5) ^ ((5 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          have h6 : (4 / 5 : ℝ) ^ (2 : ℝ) = 16 / 25 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          linarith
        linarith
      rw [h3] at h2
      have h7 : (X : ℝ) / (4 / 5) ^ ((5 : ℝ) / 4) ≤ 2 * X := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have : (4 * w : ℝ) ≤ X := by linarith
    exact_mod_cast this
  -- the first exponent
  have hex : ∃ n, 10 ^ (D - 1) ≤ 2 ^ n := ⟨4 * (D - 1), by
    calc 10 ^ (D - 1) ≤ 16 ^ (D - 1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * (D - 1)) := by rw [pow_mul]; norm_num⟩
  set n₀ := Nat.find hex with hn₀
  have hn₀spec : 10 ^ (D - 1) ≤ 2 ^ n₀ := Nat.find_spec hex
  set E := (Ico n₀ (n₀ + 5 * X)).filter (fun n => zeroCount (2 ^ n) ≤ w) with hE
  have hcount : (Ico D (D + X)).filter (fun b => ∃ n, numDigits (2 ^ n) ≤ b + w ∧
      HasRun b (2 ^ n)) ⊆ E.biUnion (fun n => Icc (numDigits (2 ^ n) - w) (numDigits (2 ^ n))) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    obtain ⟨⟨hDb, hbX⟩, n, hnl, hrun⟩ := hb
    have hbl := run_le_numDigits hrun
    have hz := zeroCount_le_of_run hrun
    rw [Finset.mem_biUnion]
    refine ⟨n, ?_, ?_⟩
    · rw [hE, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · apply Nat.find_min' hex
        exact (Nat.lt_digits_length_iff (by norm_num) _).1 (show D - 1 < numDigits (2 ^ n) by omega)
      · have h1 : numDigits (2 ^ n) ≤ D - 1 + (X + w) := by omega
        have h2 : 2 ^ n < 10 ^ (D - 1 + (X + w)) := (Nat.digits_length_le_iff (by norm_num) _).1 h1
        have h3 : 10 ^ (D - 1 + (X + w)) ≤ 2 ^ n₀ * 2 ^ (4 * (X + w)) := by
          rw [pow_add]
          apply Nat.mul_le_mul hn₀spec
          calc 10 ^ (X + w) ≤ 16 ^ (X + w) := Nat.pow_le_pow_left (by norm_num) _
            _ = 2 ^ (4 * (X + w)) := by rw [pow_mul]; norm_num
        have h4 : 2 ^ n < 2 ^ (n₀ + 4 * (X + w)) := by rw [pow_add]; omega
        have h5 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
        omega
    · rw [Finset.mem_Icc]; omega
  have hcard1 : ((Ico D (D + X)).filter (fun b => ∃ n, numDigits (2 ^ n) ≤ b + w ∧
      HasRun b (2 ^ n))).card ≤ E.card * (w + 1) := by
    refine (Finset.card_le_card hcount).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ n ∈ E, (Icc (numDigits (2 ^ n) - w) (numDigits (2 ^ n))).card
        ≤ ∑ _n ∈ E, (w + 1) := Finset.sum_le_sum fun n _ => by rw [Nat.card_Icc]; omega
      _ = E.card * (w + 1) := by rw [Finset.sum_const, smul_eq_mul]
  -- `E` by Corollary 6.2 over the classes
  set X' := 5 * X with hX'
  have hX'0 : X₀' ≤ X' := by omega
  set P := period (kOf (1 / 2) X') with hP
  have hP0 : 0 < P := period_pos _
  set T := ⌊L5 X' ^ ((3 : ℝ) / 2 - 1 / 4)⌋₊ with hT
  have hX'pos : (0 : ℝ) < X' := by rw [hX']; push_cast; linarith
  have hLX' : L ≤ L5 X' := by
    rw [hLdef]; unfold L5
    apply Real.logb_le_logb_of_le (by norm_num) hXpos
    rw [hX']; push_cast; linarith
  have hTw : (w : ℝ) < (T : ℝ) / 20 - 1 := by
    have h1 : L5 X' ^ ((3 : ℝ) / 2 - 1 / 4) - 1 < T := Nat.sub_one_lt_floor _
    have h2 : L ^ ((5 : ℝ) / 4) ≤ L5 X' ^ ((3 : ℝ) / 2 - 1 / 4) := by
      rw [show (3 : ℝ) / 2 - 1 / 4 = 5 / 4 by norm_num]
      exact Real.rpow_le_rpow hL0.le hLX' (by norm_num)
    have h3 : L ≤ L ^ ((5 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L)
        (show (1 : ℝ) ≤ 5 / 4 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) w]
    exact_mod_cast this
  have hEsub : E ⊆ (range P).biUnion (fun a => (Ico n₀ (n₀ + X')).filter
      (fun n => n % P = a % P ∧ ¬ GoodBulk 1 (1 / 20) T (2 ^ n))) := by
    intro n hn
    rw [hE, Finset.mem_filter] at hn
    rw [Finset.mem_biUnion]
    refine ⟨n % P, Finset.mem_range.2 (Nat.mod_lt _ hP0), Finset.mem_filter.2
      ⟨hn.1, (Nat.mod_mod _ _).symm, fun hg => ?_⟩⟩
    have := zeroCount_of_goodBulk hT1 hg
    have : (zeroCount (2 ^ n) : ℝ) ≤ w := by exact_mod_cast hn.2
    linarith
  set e := Real.exp (-(c' * L5 X' ^ (2 * (1 / 4 : ℝ)))) with he
  have hclass : ∑ a ∈ range P, ((Ico n₀ (n₀ + X')).filter (fun n => n % P = a % P)).card = X' := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun n => n % P) (t := range P)
      (s := Ico n₀ (n₀ + X')) (fun n _ => Finset.mem_range.2 (Nat.mod_lt _ hP0))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    refine Eq.trans ?_ this.symm
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    apply Finset.filter_congr
    intro n _
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 ha)]
  have hEcard : (E.card : ℝ) ≤ Cp * e * X' := by
    have hc1 := (Finset.card_le_card hEsub).trans Finset.card_biUnion_le
    have hc2 : (E.card : ℝ) ≤ ∑ a ∈ range P, (((Ico n₀ (n₀ + X')).filter
        (fun n => n % P = a % P ∧ ¬ GoodBulk 1 (1 / 20) T (2 ^ n))).card : ℝ) := by
      exact_mod_cast hc1
    refine hc2.trans ?_
    calc ∑ a ∈ range P, (((Ico n₀ (n₀ + X')).filter
          (fun n => n % P = a % P ∧ ¬ GoodBulk 1 (1 / 20) T (2 ^ n))).card : ℝ)
        ≤ ∑ a ∈ range P, Cp * e * (((Ico n₀ (n₀ + X')).filter (fun n => n % P = a % P)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          refine (h62 X' hX'0 n₀ a).trans ?_
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ = Cp * e * X' := by
          rw [← Finset.mul_sum]
          congr 1
          exact_mod_cast hclass
  -- the final arithmetic
  set y := Real.sqrt (Real.log X) with hy
  have hlogX1 : 1 ≤ Real.log X := by linarith
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.2 hlogX1
  have hey : e ≤ Real.exp (-(c' / 2 * y)) := by
    rw [he]
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff]
    have h1 : Real.sqrt L ≤ L5 X' ^ (2 * (1 / 4 : ℝ)) := by
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hLX'
    have h2 : y / 2 ≤ Real.sqrt L := by
      rw [hy]
      have : Real.log X / 4 ≤ L := by rw [hlogX]; nlinarith
      have h3 : Real.sqrt (Real.log X / 4) ≤ Real.sqrt L := Real.sqrt_le_sqrt this
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        at h3
      exact h3
    have : c' / 2 * y ≤ c' * Real.sqrt L := by nlinarith
    nlinarith [Real.sqrt_nonneg L]
  have hw1 : (w : ℝ) + 1 ≤ 2 * y ^ 3 := by
    have h1 : (w : ℝ) ≤ L ^ ((5 : ℝ) / 4) := by
      have : 0 ≤ L ^ ((5 : ℝ) / 4) := by positivity
      linarith
    have h2 : L ^ ((5 : ℝ) / 4) ≤ (Real.log X) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hL0.le hLlog (by norm_num)
    have h3 : (Real.log X) ^ ((5 : ℝ) / 4) ≤ y ^ 3 := by
      rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hlogX1 (by norm_num)
    have h4 : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ hy1
    linarith
  have hpoly : y ^ 3 * Real.exp (-(c' / 2 * y)) ≤ 6 * (4 / c') ^ 3 * Real.exp (-(c * y)) := by
    have hfac := Real.pow_div_factorial_le_exp (x := c' / 4 * y) (by positivity) 3
    have e3 : y ^ 3 = (4 / c') ^ 3 * (c' / 4 * y) ^ 3 := by
      rw [← mul_pow]; congr 1; field_simp
    have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6, div_le_iff₀ (by norm_num)] at hfac
    calc y ^ 3 * Real.exp (-(c' / 2 * y)) = (4 / c') ^ 3 * (c' / 4 * y) ^ 3 *
          Real.exp (-(c' / 2 * y)) := by rw [e3]
      _ ≤ (4 / c') ^ 3 * (Real.exp (c' / 4 * y) * 6) * Real.exp (-(c' / 2 * y)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 6 * (4 / c') ^ 3 * Real.exp (-(c * y)) := by
          rw [show (4 / c') ^ 3 * (Real.exp (c' / 4 * y) * 6) * Real.exp (-(c' / 2 * y)) =
            6 * (4 / c') ^ 3 * (Real.exp (c' / 4 * y) * Real.exp (-(c' / 2 * y))) by ring,
            ← Real.exp_add, hc]
          congr 2; ring
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hcr : (((Ico D (D + X)).filter (fun b => ∃ n, numDigits (2 ^ n) ≤ b + w ∧
      HasRun b (2 ^ n))).card : ℝ) ≤ E.card * ((w : ℝ) + 1) := by exact_mod_cast hcard1
  calc (((Ico D (D + X)).filter (fun b => ∃ n, numDigits (2 ^ n) ≤ b + w ∧
        HasRun b (2 ^ n))).card : ℝ)
      ≤ E.card * ((w : ℝ) + 1) := hcr
    _ ≤ (Cp * e * X') * (2 * y ^ 3) :=
        mul_le_mul hEcard hw1 (by positivity) (by positivity)
    _ = 5 * Cp * 2 * X * (y ^ 3 * e) := by rw [hX']; push_cast; ring
    _ ≤ 5 * Cp * 2 * X * (y ^ 3 * Real.exp (-(c' / 2 * y))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hey (by positivity)
    _ ≤ 5 * Cp * 2 * X * (6 * (4 / c') ^ 3 * Real.exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 5 * Cp * 2 * 6 * (4 / c') ^ 3 * X * Real.exp (-(c * y)) := by ring

end ZeroFreePowers
