import ZeroFreePowers.DigitSums
import ZeroFreePowers.Progression
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Section 7: exceptional real multipliers — the upper bound for `F`

For `t > 0` put `v_n(t) = ⌊t 2^n⌋`. `F` is the set of `t > 0` for which `v_n(t)` is zero-free for
infinitely many `n`. This module proves `dim_H F ≤ log₁₀ 9` (`dimH_setF_le`).

The zero-free integers below `X` number at most `81 X^(log₁₀ 9)` (`card_zeroFree_le`), so the
intervals `[v/2^n, (v+1)/2^n]` with `n ≥ N` and `v ≤ B 2^n` zero-free cover `F ∩ (0, B]` with
`∑ (2^-n)^s → 0` for `s > log₁₀ 9`.
-/

namespace ZeroFreePowers

open Finset

/-! ### Counting zero-free integers -/

lemma card_zfw (m : ℕ) : (zfw m).card = 9 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.card_eq_sum_ones, sum_zfw_succ, pow_succ]
    simp only [ih, Finset.sum_const, smul_eq_mul]
    rw [Nat.card_Icc]
    ring

/-- At most `9^(L+1)` zero-free integers are below `10^L`. -/
lemma card_zeroFree_lt_ten_pow (L : ℕ) :
    ((range (10 ^ L)).filter NoZeroDigit).card ≤ 9 ^ (L + 1) := by
  have hsub : (range (10 ^ L)).filter NoZeroDigit ⊆ (range (L + 1)).biUnion zfw := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.mem_biUnion]
    refine ⟨(Nat.digits 10 v).length, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := (Nat.digits_length_le_iff (by norm_num) v).2 hv.1
      omega
    · rw [mem_zfw]
      exact (noZeroDigit_iff v).1 hv.2
  calc ((range (10 ^ L)).filter NoZeroDigit).card ≤ ((range (L + 1)).biUnion zfw).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ range (L + 1), (zfw m).card := Finset.card_biUnion_le
    _ = ∑ m ∈ range (L + 1), 9 ^ m := by simp only [card_zfw]
    _ ≤ 9 ^ (L + 1) := by
        have := Nat.geomSum_lt (show 2 ≤ 9 by norm_num) (s := range (L + 1)) (n := L + 1)
          (fun m hm => Finset.mem_range.1 hm)
        simpa using this.le

/-- **Counting.** At most `81 X^(log₁₀ 9)` zero-free integers lie in `[0, X]`, for `X ≥ 1`. -/
theorem card_zeroFree_le {X : ℕ} (hX : 1 ≤ X) :
    (((range (X + 1)).filter NoZeroDigit).card : ℝ) ≤ 81 * (X : ℝ) ^ (Real.logb 10 9) := by
  set L := (Nat.digits 10 X).length with hL
  have hXL : X < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.digits_def' (by norm_num) (by omega)]; simp
  have hlow : 10 ^ (L - 1) ≤ X := by
    have := Nat.base_pow_length_digits_le 10 X (by norm_num) (by omega)
    rw [← hL] at this
    have h10 : 10 ^ L = 10 * 10 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hsub : (range (X + 1)).filter NoZeroDigit ⊆ (range (10 ^ L)).filter NoZeroDigit := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    exact ⟨by omega, hv.2⟩
  have hcard := (Finset.card_le_card hsub).trans (card_zeroFree_lt_ten_pow L)
  have h9 : (9 : ℝ) ^ (L - 1) ≤ (X : ℝ) ^ (Real.logb 10 9) := by
    have h1 : ((10 : ℝ) ^ (L - 1)) ^ (Real.logb 10 9) ≤ (X : ℝ) ^ (Real.logb 10 9) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow)
        (Real.logb_nonneg (by norm_num) (by norm_num))
    refine le_trans (le_of_eq ?_) h1
    symm
    rw [← Real.rpow_natCast (10 : ℝ) (L - 1), ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have hcardR : (((range (X + 1)).filter NoZeroDigit).card : ℝ) ≤ (9 : ℝ) ^ (L + 1) := by
    exact_mod_cast hcard
  calc (((range (X + 1)).filter NoZeroDigit).card : ℝ) ≤ (9 : ℝ) ^ (L + 1) := hcardR
    _ = 81 * 9 ^ (L - 1) := by rw [show L + 1 = (L - 1) + 2 by omega, pow_add]; ring
    _ ≤ 81 * (X : ℝ) ^ (Real.logb 10 9) := by gcongr

/-! ### A covering criterion for Hausdorff dimension -/

open MeasureTheory Metric Filter Topology

/-- If every point of `S` lies, for arbitrarily large `n`, in one of `|K n|` intervals of length
`ℓ n`, and `∑ |K n| ℓ n ^ s < ∞` for every `s > α`, then `dim_H S ≤ α`. -/
theorem dimH_le_of_cover {S : Set ℝ} {α : ℝ} (hα : 0 ≤ α) (lo : ℕ → ℕ → ℝ) (ℓ : ℕ → ℝ)
    (K : ℕ → Finset ℕ) (hℓ : Antitone ℓ) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hS : ∀ t ∈ S, ∀ N, ∃ n ≥ N, ∃ v ∈ K n, t ∈ Set.Icc (lo n v) (lo n v + ℓ n))
    (hsum : ∀ s : ℝ, α < s →
      ∑' n, ((K n).card : ENNReal) * ENNReal.ofReal (ℓ n) ^ s ≠ ⊤) :
    dimH S ≤ ENNReal.ofReal α := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  set s : NNReal := ⟨α + ε, by positivity⟩ with hs
  have hsα : α < (s : ℝ) := by
    show α < α + (ε : ℝ)
    have : (0 : ℝ) < ε := hε
    linarith
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_lt hα hsα
  set f : ℕ → ENNReal := fun n => ((K n).card : ENNReal) * ENNReal.ofReal (ℓ n) ^ (s : ℝ)
    with hf
  let T : ℕ → ℕ × ℕ → Set ℝ := fun N p =>
    if p.2 ∈ K (p.1 + N) then Set.Icc (lo (p.1 + N) p.2) (lo (p.1 + N) p.2 + ℓ (p.1 + N))
    else ∅
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) S (l := atTop)
    (fun N => ENNReal.ofReal (ℓ N)) (by simpa using ENNReal.tendsto_ofReal hℓ0) T
    (Eventually.of_forall fun N p => by
      obtain ⟨k, v⟩ := p
      simp only [T]
      split_ifs
      · rw [Real.ediam_Icc]
        apply ENNReal.ofReal_le_ofReal
        have := hℓ (show N ≤ k + N by omega)
        linarith
      · simp)
    (Eventually.of_forall fun N t ht => by
      obtain ⟨n, hn, v, hv, htv⟩ := hS t ht N
      rw [Set.mem_iUnion]
      refine ⟨(n - N, v), ?_⟩
      have h' : n - N + N = n := by omega
      simp only [T, h', hv, if_true]
      exact htv)
  have hsumN : ∀ N, ∑' p, ediam (T N p) ^ (s : ℝ) ≤ ∑' k, f (k + N) := by
    intro N
    rw [ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun k => le_of_eq ?_
    rw [tsum_eq_sum (s := K (k + N))]
    · calc ∑ v ∈ K (k + N), ediam (T N (k, v)) ^ (s : ℝ)
            = ∑ v ∈ K (k + N), ENNReal.ofReal (ℓ (k + N)) ^ (s : ℝ) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              simp only [T, hv, if_true, Real.ediam_Icc, add_sub_cancel_left]
          _ = f (k + N) := by simp [hf, Finset.sum_const, nsmul_eq_mul]
    · intro v hv
      simp only [T, hv, if_false, ediam_empty, ENNReal.zero_rpow_of_pos hs0]
  have key : μH[(s : ℝ)] S = 0 := by
    refine le_antisymm (hle.trans ?_) zero_le
    calc liminf (fun N => ∑' p, ediam (T N p) ^ (s : ℝ)) atTop
          ≤ liminf (fun N => ∑' k, f (k + N)) atTop :=
            liminf_le_liminf (Eventually.of_forall hsumN)
      _ = 0 := (ENNReal.tendsto_sum_nat_add f (hsum s hsα)).liminf_eq
      _ ≤ 0 := le_rfl
  calc dimH S ≤ (s : ENNReal) :=
        dimH_le_of_hausdorffMeasure_ne_top (by rw [key]; exact ENNReal.zero_ne_top)
    _ = ENNReal.ofReal α + ε := by
        rw [← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add hα (NNReal.coe_nonneg ε),
          ← ENNReal.ofReal_coe_nnreal (p := s)]
        rfl

/-- A real majorant makes the covering sum finite. -/
lemma cover_sum_ne_top {c : ℕ → ℕ} {ℓ : ℕ → ℝ} (hℓ : ∀ n, 0 ≤ ℓ n) {s : ℝ} (hs : 0 ≤ s)
    (g : ℕ → ℝ) (hg : Summable g) (hle : ∀ n, (c n : ℝ) * ℓ n ^ s ≤ g n) :
    ∑' n, (c n : ENNReal) * ENNReal.ofReal (ℓ n) ^ s ≠ ⊤ := by
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hℓ n) _)) (hle n)
  have hterm : ∀ n, (c n : ENNReal) * ENNReal.ofReal (ℓ n) ^ s ≤ ENNReal.ofReal (g n) := by
    intro n
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (hℓ n) hs,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  exact ENNReal.ofReal_ne_top

/-- Geometric majorant: `(2^n)^α / (2^n)^s = (2^α / 2^s)^n`. -/
lemma two_pow_rpow_div (n : ℕ) (α s : ℝ) :
    ((2 : ℝ) ^ n) ^ α * ((1 / 2 : ℝ) ^ n) ^ s = ((2 : ℝ) ^ α / 2 ^ s) ^ n := by
  have e1 : ((2 : ℝ) ^ n) ^ α = ((2 : ℝ) ^ α) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ α) n,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have e2 : ((1 / 2 : ℝ) ^ n) ^ s = (((2 : ℝ) ^ s) ^ n)⁻¹ := by
    rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_natCast ((2 : ℝ) ^ s) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e1, e2, div_pow, div_eq_mul_inv]

/-! ### The set `F` -/

/-- `v_n(t) = ⌊t 2^n⌋`. -/
noncomputable def vn (t : ℝ) (n : ℕ) : ℕ := ⌊t * 2 ^ n⌋₊

/-- `F`: the `t > 0` with `v_n(t)` zero-free for infinitely many `n`. -/
def setF : Set ℝ := {t | 0 < t ∧ ∀ N, ∃ n ≥ N, NoZeroDigit (vn t n)}

lemma vn_le {t : ℝ} {B : ℕ} (ht : t ≤ B) (n : ℕ) : vn t n ≤ B * 2 ^ n := by
  unfold vn
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right ht (by positivity)

lemma mem_Icc_vn {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t ∈ Set.Icc ((vn t n : ℝ) / 2 ^ n) ((vn t n : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Nat.floor_le (mul_nonneg ht h2.le)
  have h3 := Nat.lt_floor_add_one (t * 2 ^ n)
  unfold vn
  constructor
  · rw [div_le_iff₀ h2]; exact h1
  · have e : (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n =
        ((⌊t * 2 ^ n⌋₊ : ℝ) + 1) / 2 ^ n := by rw [one_div_pow, add_div]
    rw [e, le_div_iff₀ h2]
    exact h3.le

/-- If every point of `S ⊆ (0, B]` has `P (v_n t)` for infinitely many `n`, and at most
`C (B 2^n)^α` integers `v ≤ B 2^n` satisfy `P`, then `dim_H S ≤ α`. -/
theorem dimH_le_of_count {S : Set ℝ} {α C : ℝ} (hα : 0 ≤ α) (P : ℕ → Prop) [DecidablePred P]
    {B : ℕ} (hB : 1 ≤ B)
    (hS : ∀ t ∈ S, 0 < t ∧ t ≤ B ∧ ∀ N, ∃ n ≥ N, P (vn t n))
    (hcount : ∀ X : ℕ, 1 ≤ X → (((Finset.range (X + 1)).filter P).card : ℝ) ≤ C * (X : ℝ) ^ α) :
    dimH S ≤ ENNReal.ofReal α := by
  refine dimH_le_of_cover hα (fun n v => (v : ℝ) / 2 ^ n) (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => (Finset.range (B * 2 ^ n + 1)).filter P) ?_ ?_ ?_ ?_
  · exact fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro t ht N
    obtain ⟨ht0, htB, hinf⟩ := hS t ht
    obtain ⟨n, hn, hP⟩ := hinf N
    refine ⟨n, hn, vn t n, ?_, mem_Icc_vn ht0.le n⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (vn_le htB n), hP⟩
  · intro s hs
    have hr : (2 : ℝ) ^ α / 2 ^ s < 1 := by
      rw [div_lt_one (by positivity)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
    refine cover_sum_ne_top (fun n => by positivity) (hα.trans hs.le)
      (fun n => C * (B : ℝ) ^ α * ((2 : ℝ) ^ α / 2 ^ s) ^ n)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left _) fun n => ?_
    have hX : 1 ≤ B * 2 ^ n := le_trans hB (Nat.le_mul_of_pos_right _ (by positivity))
    have hc := hcount _ hX
    have hC : 0 ≤ C := by
      have h0 : (0 : ℝ) ≤ (((Finset.range (B * 2 ^ n + 1)).filter P).card : ℝ) := Nat.cast_nonneg _
      have hpos : (0 : ℝ) < ((B * 2 ^ n : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos (by
        exact_mod_cast (show 0 < B * 2 ^ n by omega)) _
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hpos]
    calc (((Finset.range (B * 2 ^ n + 1)).filter P).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s
        ≤ C * ((B * 2 ^ n : ℕ) : ℝ) ^ α * ((1 / 2 : ℝ) ^ n) ^ s :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = C * (B : ℝ) ^ α * (((2 : ℝ) ^ n) ^ α * ((1 / 2 : ℝ) ^ n) ^ s) := by
          push_cast
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ = C * (B : ℝ) ^ α * ((2 : ℝ) ^ α / 2 ^ s) ^ n := by rw [two_pow_rpow_div]

/-- **Theorem 7.1, upper bound for `F`:** `dim_H F ≤ log₁₀ 9`. -/
theorem dimH_setF_le : dimH setF ≤ ENNReal.ofReal (Real.logb 10 9) := by
  have hα : 0 ≤ Real.logb 10 9 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hsub : setF ⊆ ⋃ B : ℕ, {t | 0 < t ∧ t ≤ ((B + 1 : ℕ) : ℝ) ∧
      ∀ N, ∃ n ≥ N, NoZeroDigit (vn t n)} := by
    intro t ht
    obtain ⟨B, hB⟩ := exists_nat_ge t
    exact Set.mem_iUnion.2 ⟨B, ht.1, by push_cast; linarith, ht.2⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun B => ?_
  exact dimH_le_of_count hα NoZeroDigit (B := B + 1) (by omega) (fun t ht => ht)
    (fun X hX => card_zeroFree_le hX)

/-! ### Counting from bounds at powers of ten -/

/-- If at most `C r^L` integers below `10^L` satisfy `Q`, then at most `C r X^(log₁₀ r)` integers
in `[0, X]` do. -/
theorem card_filter_le_rpow {Q : ℕ → Prop} [DecidablePred Q] {C r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : ∀ L, (((range (10 ^ L)).filter Q).card : ℝ) ≤ C * r ^ L) {X : ℕ} (hX : 1 ≤ X) :
    (((range (X + 1)).filter Q).card : ℝ) ≤ C * r * (X : ℝ) ^ (Real.logb 10 r) := by
  set L := (Nat.digits 10 X).length with hL
  have hXL : X < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.digits_def' (by norm_num) (by omega)]; simp
  have hlow : 10 ^ (L - 1) ≤ X := by
    have := Nat.base_pow_length_digits_le 10 X (by norm_num) (by omega)
    rw [← hL] at this
    have h10 : 10 ^ L = 10 * 10 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hsub : (range (X + 1)).filter Q ⊆ (range (10 ^ L)).filter Q := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    exact ⟨by omega, hv.2⟩
  have hcard : (((range (X + 1)).filter Q).card : ℝ) ≤ C * r ^ L :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) (h L)
  have hrL : r ^ (L - 1) ≤ (X : ℝ) ^ (Real.logb 10 r) := by
    have h1 : ((10 : ℝ) ^ (L - 1)) ^ (Real.logb 10 r) ≤ (X : ℝ) ^ (Real.logb 10 r) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow)
        (Real.logb_nonneg (by norm_num) hr)
    refine le_trans (le_of_eq ?_) h1
    symm
    rw [← Real.rpow_natCast (10 : ℝ) (L - 1), ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  calc (((range (X + 1)).filter Q).card : ℝ) ≤ C * r ^ L := hcard
    _ = C * r * r ^ (L - 1) := by
        rw [show L = (L - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    _ ≤ C * r * (X : ℝ) ^ (Real.logb 10 r) :=
        mul_le_mul_of_nonneg_left hrL (mul_nonneg hC (by linarith))

/-! ### The set `G` -/

/-- `G`: the `t > 0` with `v_n(t)` and `v_{n+1}(t)` both zero-free for infinitely many `n`. -/
def setG : Set ℝ :=
  {t | 0 < t ∧ ∀ N, ∃ n ≥ N, NoZeroDigit (vn t n) ∧ NoZeroDigit (vn t (n + 1))}

/-- The growth rate `b = (9 + √65)/2`, the larger root of `b² = 9b - 4`. -/
noncomputable def bG : ℝ := (9 + Real.sqrt 65) / 2

lemma bG_sq : bG ^ 2 = 9 * bG - 4 := by
  unfold bG
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 65 by norm_num)
  nlinarith [h]

lemma bG_gt : 8 < bG := by
  unfold bG
  have : (7 : ℝ) < Real.sqrt 65 := by
    rw [show (7 : ℝ) = Real.sqrt 49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- No digit pair `51, 52, 53, 54` (a `5` directly above a digit `1`–`4`). -/
def NoPair (v : ℕ) : Prop := ∀ i, digit v (i + 1) = 5 → digit v i = 0 ∨ 5 ≤ digit v i

noncomputable instance : DecidablePred NoPair := Classical.decPred _

lemma noPair_zero : NoPair 0 := by
  intro i h
  simp [digit] at h

/-- If `v` and `2v + e` (`e ≤ 1`) are zero-free, `v` has none of the pairs `51, 52, 53, 54`. -/
lemma noPair_of {v e : ℕ} (he : e ≤ 1) (h2 : NoZeroDigit (2 * v + e)) : NoPair v := by
  intro i h5
  by_contra hcon
  push Not at hcon
  set P := 10 ^ i with hP
  have hP0 : 0 < P := by positivity
  set q := v / P with hq
  have hdq : digit v i = q % 10 := rfl
  have h5q : q / 10 % 10 = 5 := by
    have : digit v (i + 1) = v / P / 10 % 10 := by
      unfold digit; rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [this] at h5; exact h5
  have hdiv : (2 * v + e) / P = 2 * q + (2 * (v % P) + e) / P := by
    conv_lhs => rw [← Nat.div_add_mod v P]
    rw [show 2 * (P * (v / P) + v % P) + e = (2 * (v % P) + e) + P * (2 * (v / P)) by ring,
      Nat.add_mul_div_left _ _ hP0]
    ring
  have hc : (2 * (v % P) + e) / P ≤ 1 := by
    have := Nat.mod_lt v hP0
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hP0]
    omega
  have hzero : digit (2 * v + e) (i + 1) = 0 := by
    have : digit (2 * v + e) (i + 1) = (2 * v + e) / P / 10 % 10 := by
      unfold digit; rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [this, hdiv]
    have hq4 : q % 10 ≤ 4 := by rw [← hdq]; omega
    have e1 : (2 * q + (2 * (v % P) + e) / P) / 10 =
        2 * (q / 10) + (2 * (q % 10) + (2 * (v % P) + e) / P) / 10 := by omega
    have e2 : (2 * (q % 10) + (2 * (v % P) + e) / P) / 10 = 0 := by
      apply Nat.div_eq_of_lt
      omega
    rw [e1, e2, add_zero]
    omega
  have hbig : 10 ^ (i + 2) ≤ 2 * v + e := by
    have hq5 : 50 ≤ q := by omega
    have : P * 50 ≤ v := by
      have := Nat.div_mul_le_self v P
      calc P * 50 ≤ P * q := Nat.mul_le_mul_left _ hq5
        _ = v / P * P := by rw [hq, mul_comm]
        _ ≤ v := Nat.div_mul_le_self v P
    rw [pow_add, ← hP]
    omega
  exact not_noZeroDigit_of_digit hzero (by
    calc 10 ^ (i + 1 + 1) = 10 ^ (i + 2) := rfl
      _ ≤ 2 * v + e := hbig) h2

/-- The weight `b - 8` on words ending in `5`, `1` on the others. -/
noncomputable def wtG (v : ℕ) : ℝ := if v % 10 = 5 then bG - 8 else 1

lemma digit_add_ten_mul_zero {d v : ℕ} (hd : d < 10) : digit (d + 10 * v) 0 = d := by
  rw [digit_zero]; omega

lemma digit_add_ten_mul_succ {d v : ℕ} (hd : d < 10) (i : ℕ) :
    digit (d + 10 * v) (i + 1) = digit v i := by
  rw [digit_succ]; congr 1; omega

lemma noPair_add_ten_mul {d v : ℕ} (hd : d < 10) :
    NoPair (d + 10 * v) ↔ NoPair v ∧ (v % 10 = 5 → d = 0 ∨ 5 ≤ d) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun h5 => ?_⟩
    · have := h (i + 1) (by rw [digit_add_ten_mul_succ hd]; exact hi)
      rwa [digit_add_ten_mul_succ hd] at this
    · have := h 0 (by rw [digit_add_ten_mul_succ hd, digit_zero]; exact h5)
      rwa [digit_add_ten_mul_zero hd] at this
  · rintro ⟨h, h5⟩ i hi
    cases i with
    | zero =>
      rw [digit_add_ten_mul_succ hd, digit_zero] at hi
      rw [digit_add_ten_mul_zero hd]
      exact h5 hi
    | succ j =>
      rw [digit_add_ten_mul_succ hd] at hi ⊢
      exact h j hi

lemma inner_wtG (v : ℕ) :
    ∑ d ∈ (Icc 1 9 : Finset ℕ), (if v % 10 = 5 → d = 0 ∨ 5 ≤ d then wtG d else 0) =
      bG * wtG v := by
  rw [sum_Icc_one_nine]
  have hb := bG_sq
  by_cases h5 : v % 10 = 5
  · simp only [h5, wtG, true_imp_iff]
    norm_num
    nlinarith [hb]
  · simp only [h5, wtG, false_imp_iff, if_true]
    norm_num
    ring

/-- `∑ wt(v) = b^m` over zero-free `m`-digit words without the four pairs. -/
lemma sum_wtG (m : ℕ) : ∑ v ∈ (zfw m).filter NoPair, wtG v = bG ^ m := by
  induction m with
  | zero =>
    rw [show zfw 0 = {0} by decide, Finset.filter_singleton, if_pos noPair_zero]
    simp [wtG]
  | succ m ih =>
    rw [Finset.sum_filter, sum_zfw_succ, Finset.sum_comm, pow_succ, ← ih, Finset.sum_filter,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hterm : ∀ d ∈ (Icc 1 9 : Finset ℕ), (if NoPair (d + 10 * v) then wtG (d + 10 * v)
        else 0) = if NoPair v then (if v % 10 = 5 → d = 0 ∨ 5 ≤ d then wtG d else 0) else 0 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd10 : d < 10 := by omega
      have hw : wtG (d + 10 * v) = wtG d := by
        unfold wtG; rw [show (d + 10 * v) % 10 = d % 10 by omega]
      have hiff := noPair_add_ten_mul (v := v) hd10
      by_cases hn : NoPair v
      · by_cases h5 : (v % 10 = 5 → d = 0 ∨ 5 ≤ d)
        · rw [if_pos (hiff.2 ⟨hn, h5⟩), if_pos hn, if_pos h5, hw]
        · rw [if_neg (fun h => h5 (hiff.1 h).2), if_pos hn, if_neg h5]
      · rw [if_neg (fun h => hn (hiff.1 h).1), if_neg hn]
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : NoPair v
    · simp only [hn, if_true]
      rw [inner_wtG]; ring
    · simp [hn]

lemma card_noPair_le (m : ℕ) :
    (((zfw m).filter NoPair).card : ℝ) ≤ bG ^ m / (bG - 8) := by
  have hb := bG_gt
  rw [le_div_iff₀ (by linarith), ← sum_wtG m, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold wtG
  split_ifs
  · simp
  · simp; linarith [show bG < 9 by
      unfold bG
      have : Real.sqrt 65 < 9 := by
        rw [show (9 : ℝ) = Real.sqrt 81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith]

/-- The integer test for `G`. -/
def PG (v : ℕ) : Prop := NoZeroDigit v ∧ (NoZeroDigit (2 * v) ∨ NoZeroDigit (2 * v + 1))

instance : DecidablePred PG := fun v => by unfold PG; infer_instance

lemma card_PG_pow_le (L : ℕ) :
    (((range (10 ^ L)).filter PG).card : ℝ) ≤ bG / ((bG - 1) * (bG - 8)) * bG ^ L := by
  have hb := bG_gt
  have hsub : (range (10 ^ L)).filter PG ⊆
      (range (L + 1)).biUnion fun m => (zfw m).filter NoPair := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.mem_biUnion]
    refine ⟨(Nat.digits 10 v).length, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := (Nat.digits_length_le_iff (by norm_num) v).2 hv.1
      omega
    · rw [Finset.mem_filter, mem_zfw]
      refine ⟨(noZeroDigit_iff v).1 hv.2.1, ?_⟩
      rcases hv.2.2 with h | h
      · exact noPair_of (e := 0) (by norm_num) (by simpa using h)
      · exact noPair_of (by norm_num) h
  calc (((range (10 ^ L)).filter PG).card : ℝ)
      ≤ (((range (L + 1)).biUnion fun m => (zfw m).filter NoPair).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ m ∈ range (L + 1), (((zfw m).filter NoPair).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ range (L + 1), bG ^ m / (bG - 8) :=
        Finset.sum_le_sum fun m _ => card_noPair_le m
    _ = (bG ^ (L + 1) - 1) / (bG - 1) / (bG - 8) := by
        rw [← Finset.sum_div, geom_sum_eq (by linarith)]
    _ ≤ bG ^ (L + 1) / (bG - 1) / (bG - 8) := by
        gcongr
        all_goals linarith
    _ = bG / ((bG - 1) * (bG - 8)) * bG ^ L := by
        rw [pow_succ]; field_simp

lemma vn_succ {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    vn t (n + 1) = 2 * vn t n ∨ vn t (n + 1) = 2 * vn t n + 1 := by
  unfold vn
  set x := t * 2 ^ n with hx
  have hx0 : 0 ≤ x := by positivity
  have hxx : t * 2 ^ (n + 1) = 2 * x := by rw [hx, pow_succ]; ring
  rw [hxx]
  have h1 : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le hx0])
  have h2 : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := (Nat.floor_lt (by positivity)).2 (by
    push_cast; linarith [Nat.lt_floor_add_one x])
  omega

/-- **Theorem 7.1, upper bound for `G`:** `dim_H G ≤ log₁₀ b` with `b = (9 + √65)/2`. -/
theorem dimH_setG_le : dimH setG ≤ ENNReal.ofReal (Real.logb 10 bG) := by
  have hb := bG_gt
  have hα : 0 ≤ Real.logb 10 bG := Real.logb_nonneg (by norm_num) (by linarith)
  have hsub : setG ⊆ ⋃ B : ℕ, {t | 0 < t ∧ t ≤ ((B + 1 : ℕ) : ℝ) ∧
      ∀ N, ∃ n ≥ N, PG (vn t n)} := by
    intro t ht
    obtain ⟨B, hB⟩ := exists_nat_ge t
    refine Set.mem_iUnion.2 ⟨B, ht.1, by push_cast; linarith, fun N => ?_⟩
    obtain ⟨n, hn, h1, h2⟩ := ht.2 N
    refine ⟨n, hn, h1, ?_⟩
    rcases vn_succ ht.1.le n with h | h
    · exact Or.inl (h ▸ h2)
    · exact Or.inr (h ▸ h2)
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun B => ?_
  exact dimH_le_of_count hα PG (B := B + 1) (by omega) (fun t ht => ht)
    (fun X hX => card_filter_le_rpow (by linarith)
      (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) card_PG_pow_le hX)

end ZeroFreePowers
