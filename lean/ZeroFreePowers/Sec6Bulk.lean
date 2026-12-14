import ZeroFreePowers.Sec6Cor63

/-!
# Section 6: the last `T` digits from windows that halve in length

`bulkCount d w x T` counts the occurrences of `w` among the `T - d + 1` starts in the last `T`
digits of `x`. `bulk_of_windows`: if for each `i < R` the window of positions
`J_i, …, 2J_i - 1` with `J_i = ⌊T / 2^(i+1)⌋` has all frequencies within `δ'` of `10^-d`, then
the frequencies among the last `T` digits are within
`δ' + (T / 2^R + R d + 1) / (T - d + 1)` of `10^-d`.
-/

namespace ZeroFreePowers

open Finset

/-- The occurrences of `w` among the starts `0, …, T - d` (the last `T` digits). -/
def bulkCount (d w x T : ℕ) : ℕ := ((range (T - d + 1)).filter (fun p => x / 10 ^ p % 10 ^ d = w)).card

/-- `x` has at least `T` digits and every `d`-digit word has frequency within `δ` of `10^-d`
among the starts in its last `T` digits. -/
def GoodBulk (d : ℕ) (δ : ℝ) (T x : ℕ) : Prop :=
  10 ^ (T - 1) ≤ x ∧ ∀ w < 10 ^ d, |(bulkCount d w x T : ℝ) / (T - d + 1 : ℕ) - 1 / 10 ^ d| ≤ δ

noncomputable instance (d : ℕ) (δ : ℝ) (T x : ℕ) : Decidable (GoodBulk d δ T x) := Classical.dec _

lemma two_mul_div_succ_le (T i : ℕ) : 2 * (T / 2 ^ (i + 2)) ≤ T / 2 ^ (i + 1) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

lemma two_mul_div_le_of_lt {T i i' : ℕ} (h : i < i') : 2 * (T / 2 ^ (i' + 1)) ≤ T / 2 ^ (i + 1) := by
  have h1 : T / 2 ^ (i' + 1) ≤ T / 2 ^ (i + 2) :=
    Nat.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have := two_mul_div_succ_le T i
  omega

lemma sum_div_pow_ge (T R : ℕ) :
    (T : ℝ) * (1 - 1 / 2 ^ R) - R ≤ ∑ i ∈ range R, ((T / 2 ^ (i + 1) : ℕ) : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have h : (T : ℝ) / 2 ^ (R + 1) - 1 ≤ ((T / 2 ^ (R + 1) : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := T) (show 0 < 2 ^ (R + 1) by positivity)
      have h' : (T : ℝ) < ((T / 2 ^ (R + 1) : ℕ) : ℝ) * 2 ^ (R + 1) + 2 ^ (R + 1) := by
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have e : (T : ℝ) * (1 - 1 / 2 ^ (R + 1)) - (R + 1 : ℕ) =
        (T * (1 - 1 / 2 ^ R) - R) + ((T : ℝ) / 2 ^ (R + 1) - 1) := by
      push_cast; field_simp; ring
    rw [e]
    linarith

/-- **The last `T` digits from the windows.** -/
theorem bulk_of_windows {d T R x : ℕ} {δ' : ℝ} (hd : 1 ≤ d) (hδ' : 0 ≤ δ')
    (hJd : ∀ i < R, d ≤ T / 2 ^ (i + 1))
    (hgood : ∀ i < R, ∀ w < 10 ^ d, |(wordCount d w x (T / 2 ^ (i + 1)) : ℝ) /
      (T / 2 ^ (i + 1) - d + 1 : ℕ) - 1 / 10 ^ d| ≤ δ') :
    ∀ w < 10 ^ d, |(bulkCount d w x T : ℝ) / (T - d + 1 : ℕ) - 1 / 10 ^ d| ≤
      δ' + ((T : ℝ) / 2 ^ R + R * d + 1) / (T - d + 1 : ℕ) := by
  classical
  intro w hw
  set Ji : ℕ → ℕ := fun i => T / 2 ^ (i + 1) with hJi
  set P : ℕ → Prop := fun p => x / 10 ^ p % 10 ^ d = w with hP
  set W : ℕ → Finset ℕ := fun i => Icc (Ji i) (2 * Ji i - d) with hW
  have hJiT : ∀ i, 2 * Ji i ≤ T := fun i => by
    simp only [hJi]
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.mul_div_le _ _).trans (Nat.div_le_self _ _)
  have hdisj : (↑(range R) : Set ℕ).PairwiseDisjoint W := by
    intro i hi i' hi' hii'
    have hdi := hJd i (Finset.mem_range.1 hi)
    have hdi' := hJd i' (Finset.mem_range.1 hi')
    simp only [Function.onFun, hW]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_Icc] at hp hp'
    rcases lt_or_gt_of_ne hii' with h | h
    · have := two_mul_div_le_of_lt (T := T) h
      simp only [hJi] at hp hp'
      omega
    · have := two_mul_div_le_of_lt (T := T) h
      simp only [hJi] at hp hp'
      omega
  set U := (range R).biUnion W with hU
  have hUsub : U ⊆ range (T - d + 1) := by
    intro p hp
    simp only [hU, Finset.mem_biUnion, Finset.mem_range, hW, Finset.mem_Icc] at hp
    obtain ⟨i, hi, hp1, hp2⟩ := hp
    have := hJiT i
    have := hJd i hi
    rw [Finset.mem_range]
    simp only [hJi] at *
    omega
  have hcardW : ∀ i < R, (W i).card = Ji i - d + 1 := by
    intro i hi
    simp only [hW]
    rw [Nat.card_Icc]
    have := hJd i hi
    simp only [hJi] at *
    omega
  have hcardU : U.card = ∑ i ∈ range R, (Ji i - d + 1) := by
    rw [hU, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i hi => hcardW i (Finset.mem_range.1 hi)
  set S := ∑ i ∈ range R, wordCount d w x (Ji i) with hS
  have hSU : (U.filter P).card = S := by
    rw [hU, Finset.filter_biUnion, Finset.card_biUnion]
    · rfl
    · intro i hi i' hi' hii'
      exact Finset.disjoint_filter_filter (hdisj hi hi' hii')
  have hlow : S ≤ bulkCount d w x T := by
    rw [← hSU]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hUsub)
  set N := T - d + 1 with hN
  have hUN : U.card ≤ N := by
    have := Finset.card_le_card hUsub
    rwa [Finset.card_range] at this
  have hup : bulkCount d w x T ≤ S + (N - U.card) := by
    unfold bulkCount
    have hsplit : (range N).filter P ⊆ U.filter P ∪ (range N \ U) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      by_cases hpU : p ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpU, hp.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hp.1, hpU⟩)
    refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
    rw [hSU, Finset.card_sdiff_of_subset hUsub, Finset.card_range]
  -- the uncovered starts
  have hunc : ((N - U.card : ℕ) : ℝ) ≤ (T : ℝ) / 2 ^ R + R * d + 1 := by
    have hsum : (T : ℝ) * (1 - 1 / 2 ^ R) - R ≤ ∑ i ∈ range R, ((Ji i : ℕ) : ℝ) :=
      sum_div_pow_ge T R
    have hterm : ∀ i ∈ range R, (((Ji i - d + 1 : ℕ)) : ℝ) = (Ji i : ℝ) - d + 1 := by
      intro i hi
      have := hJd i (Finset.mem_range.1 hi)
      simp only [hJi] at this ⊢
      push_cast [Nat.cast_sub this]
      ring
    rw [Nat.cast_sub hUN, hcardU, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hNr : (N : ℝ) ≤ T + 1 := by
      have : N ≤ T + 1 := by omega
      exact_mod_cast this
    have : (T : ℝ) * (1 - 1 / 2 ^ R) = T - T / 2 ^ R := by ring
    nlinarith
  -- the bound for `S`
  have hSdev : |(S : ℝ) - (U.card : ℝ) / 10 ^ d| ≤ δ' * U.card := by
    have e : (S : ℝ) - (U.card : ℝ) / 10 ^ d = ∑ i ∈ range R,
        ((wordCount d w x (Ji i) : ℝ) - ((Ji i - d + 1 : ℕ) : ℝ) / 10 ^ d) := by
      rw [Finset.sum_sub_distrib, hS, hcardU]
      push_cast
      rw [Finset.sum_div]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hU' : (U.card : ℝ) = ∑ i ∈ range R, ((Ji i - d + 1 : ℕ) : ℝ) := by
      rw [hcardU]; push_cast; rfl
    rw [hU', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := hgood i (Finset.mem_range.1 hi) w hw
    have hpos : (0 : ℝ) < ((Ji i - d + 1 : ℕ) : ℝ) := by positivity
    have e2 : (wordCount d w x (Ji i) : ℝ) - ((Ji i - d + 1 : ℕ) : ℝ) / 10 ^ d =
        ((Ji i - d + 1 : ℕ) : ℝ) * ((wordCount d w x (Ji i) : ℝ) / ((Ji i - d + 1 : ℕ) : ℝ) -
          1 / 10 ^ d) := by field_simp
    rw [e2, abs_mul, abs_of_pos hpos]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h hpos.le
  -- combine
  have hN0 : (0 : ℝ) < N := by positivity
  have hp0 : (0 : ℝ) ≤ 1 / 10 ^ d := by positivity
  have hp1 : (1 : ℝ) / 10 ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hUr : (U.card : ℝ) ≤ N := by exact_mod_cast hUN
  have hlowr : (S : ℝ) ≤ bulkCount d w x T := by exact_mod_cast hlow
  have hupr : (bulkCount d w x T : ℝ) ≤ S + ((N - U.card : ℕ) : ℝ) := by exact_mod_cast hup
  rw [Nat.cast_sub hUN] at hupr hunc
  set B := (bulkCount d w x T : ℝ) with hB
  set p := (1 : ℝ) / 10 ^ d with hpdef
  have hSdev' : |(S : ℝ) - p * U.card| ≤ δ' * U.card := by
    have : (U.card : ℝ) / 10 ^ d = p * U.card := by rw [hpdef]; ring
    rw [← this]; exact hSdev
  have h1 : δ' * (U.card : ℝ) ≤ δ' * N := mul_le_mul_of_nonneg_left hUr hδ'
  have h2 : p * ((N : ℝ) - U.card) ≤ N - U.card := mul_le_of_le_one_left (by linarith) hp1
  have key : |B - p * N| ≤ δ' * N + ((T : ℝ) / 2 ^ R + R * d + 1) := by
    rw [abs_le] at hSdev' ⊢
    constructor <;> nlinarith
  have e1 : B / N - p = (B - p * N) / N := by field_simp
  rw [e1, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have e2 : (δ' + ((T : ℝ) / 2 ^ R + R * d + 1) / N) * N = δ' * N + ((T : ℝ) / 2 ^ R + R * d + 1) := by
    field_simp
  rw [e2]
  exact key

end ZeroFreePowers
