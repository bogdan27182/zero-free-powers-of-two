import ZeroFreePowers.Sec6Digits

/-!
# Section 6: definitions, and the window from its blocks

* `L5 X = log₅ X`, `kOf κ X = ⌊κ L⌋`, `JOf A X = ⌊A L⌋`.
* `Lemma64 κ`: the statement of **Lemma 6.4** (the exponential sum on one progression), used
  as a hypothesis in Section 6, in the way `BakerBound` is used in Section 5.
* `wordCount d w x J`: the occurrences of the `d`-digit word `w` among the `J - d + 1` starts in
  the positions `J, …, 2J - 1` of `x` (from zero at the units); `GoodWindow d δ J x`: `x` has
  these positions and every word has frequency within `δ` of `10^-d`.
* `window_of_blocks`: if each of the `⌊J/m⌋` blocks of length `m` has all word counts within
  `θ` of their mean, the frequencies in the window are within
  `θ + (J - d + 1 - ⌊J/m⌋ (m - d + 1))/(J - d + 1)` of `10^-d`.
* `prog_bad_le`: the union bound over blocks and words along a progression of exponents.
-/

namespace ZeroFreePowers

open Finset

/-- `log₅ X`. -/
noncomputable def L5 (X : ℕ) : ℝ := Real.logb 5 X

/-- The length `k = ⌊κ log₅ X⌋` of the prescribed ending. -/
noncomputable def kOf (κ : ℝ) (X : ℕ) : ℕ := ⌊κ * L5 X⌋₊

/-- The depth `J = ⌊A log₅ X⌋` of the window. -/
noncomputable def JOf (A : ℝ) (X : ℕ) : ℕ := ⌊A * L5 X⌋₊

/-- **The statement of Lemma 6.4.** For `g = 2^(P_k)` and every progression length `M` of a class
modulo `P_k` in an interval of `X` exponents, `|∑_{h<M} e(u g^h / 5^γ)| ≪ exp(-c L/A²) M`,
uniformly for `J/2 ≤ γ ≤ 2J` and `5 ∤ u`. -/
def Lemma64 (κ : ℝ) : Prop :=
  ∃ A₀ c C : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ A : ℝ, A₀ ≤ A → A ≤ Real.sqrt (L5 X) →
    ∀ γ u M : ℕ, (JOf A X : ℝ) / 2 ≤ γ → γ ≤ 2 * JOf A X → ¬ 5 ∣ u →
      (X : ℝ) / (2 * period (kOf κ X)) ≤ M → (M : ℝ) ≤ X / period (kOf κ X) + 1 →
      ‖∑ h ∈ range M, ex ((u * (2 ^ period (kOf κ X)) ^ h : ℕ) / 5 ^ γ)‖ ≤
        C * Real.exp (-(c * L5 X / A ^ 2)) * M

/-- The occurrences of `w` among the starts `J, …, 2J - d` of `x`. -/
def wordCount (d w x J : ℕ) : ℕ :=
  ((Icc J (2 * J - d)).filter (fun p => x / 10 ^ p % 10 ^ d = w)).card

/-- The window of positions `J, …, 2J - 1` exists and every `d`-digit word has frequency within
`δ` of `10^-d`. -/
def GoodWindow (d : ℕ) (δ : ℝ) (J x : ℕ) : Prop :=
  10 ^ (2 * J) ≤ x ∧ ∀ w < 10 ^ d, |(wordCount d w x J : ℝ) / (J - d + 1 : ℕ) - 1 / 10 ^ d| ≤ δ

noncomputable instance (d : ℕ) (δ : ℝ) (J x : ℕ) : Decidable (GoodWindow d δ J x) :=
  Classical.dec _

lemma window_digit {y m p d : ℕ} (h : p + d ≤ m) :
    y % 10 ^ m / 10 ^ p % 10 ^ d = y / 10 ^ p % 10 ^ d := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, ← pow_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 h)]

/-- A block count as a count of starts in the window. -/
lemma blockCount_eq_card {d w x a m : ℕ} (hdm : d ≤ m) :
    blockCount d w (x / 10 ^ a % 10 ^ m) (m - d + 1) =
      ((Ico a (a + (m - d + 1))).filter (fun p => x / 10 ^ p % 10 ^ d = w)).card := by
  unfold blockCount
  apply Finset.card_nbij' (fun p' => a + p') (fun p => p - a)
  · intro p' hp'
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_Ico] at hp' ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [window_digit (by omega), Nat.div_div_eq_div_mul, ← pow_add] at hp'
    exact hp'.2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_Ico] at hp ⊢
    refine ⟨by omega, ?_⟩
    rw [window_digit (by omega), Nat.div_div_eq_div_mul, ← pow_add,
      show a + (p - a) = p by omega]
    exact hp.2
  · intro p' _
    simp
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hp
    simp only
    omega

/-- **The window from its blocks.** -/
theorem window_of_blocks {d J m x : ℕ} {θ : ℝ} (hd : 1 ≤ d) (hdm : d ≤ m) (hJ : d ≤ J)
    (hθ : 0 ≤ θ)
    (hgood : ∀ i < J / m, ∀ w < 10 ^ d,
      |(blockCount d w (x / 10 ^ (J + i * m) % 10 ^ m) (m - d + 1) : ℝ) -
        (m - d + 1 : ℕ) / 10 ^ d| ≤ θ * (m - d + 1 : ℕ)) :
    ∀ w < 10 ^ d, |(wordCount d w x J : ℝ) / (J - d + 1 : ℕ) - 1 / 10 ^ d| ≤
      θ + ((J - d + 1 - J / m * (m - d + 1) : ℕ) : ℝ) / (J - d + 1 : ℕ) := by
  classical
  intro w hw
  set q := J / m with hq
  set N := m - d + 1 with hN
  set T := J - d + 1 with hT
  set P : ℕ → Prop := fun p => x / 10 ^ p % 10 ^ d = w with hP
  set inner : ℕ → Finset ℕ := fun i => Ico (J + i * m) (J + i * m + N) with hinner
  have hqm : q * m ≤ J := Nat.div_mul_le_self J m
  have hdisj : (↑(range q) : Set ℕ).PairwiseDisjoint inner := by
    intro i _ i' _ hii'
    simp only [Function.onFun, hinner]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_Ico] at hp hp'
    rcases lt_or_gt_of_ne hii' with h | h
    · have : (i + 1) * m ≤ i' * m := Nat.mul_le_mul_right m h
      have e : (i + 1) * m = i * m + m := by ring
      omega
    · have : (i' + 1) * m ≤ i * m := Nat.mul_le_mul_right m h
      have e : (i' + 1) * m = i' * m + m := by ring
      omega
  set U := (range q).biUnion inner with hU
  have hUsub : U ⊆ Icc J (2 * J - d) := by
    intro p hp
    simp only [hU, Finset.mem_biUnion, Finset.mem_range, hinner, Finset.mem_Ico] at hp
    obtain ⟨i, hi, hp1, hp2⟩ := hp
    have : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
    have e : (i + 1) * m = i * m + m := by ring
    rw [Finset.mem_Icc]
    omega
  have hcardU : U.card = q * N := by
    rw [hU, Finset.card_biUnion hdisj]
    simp [hinner]
  have hcardIcc : (Icc J (2 * J - d)).card = T := by
    rw [Nat.card_Icc]; omega
  -- the count over the blocks
  set S := ∑ i ∈ range q, blockCount d w (x / 10 ^ (J + i * m) % 10 ^ m) N with hS
  have hSU : (U.filter P).card = S := by
    rw [hU, Finset.filter_biUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hN, blockCount_eq_card hdm]
    · intro i hi i' hi' hii'
      exact Finset.disjoint_filter_filter (hdisj hi hi' hii')
  have hlow : S ≤ wordCount d w x J := by
    rw [← hSU]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hUsub)
  have hup : wordCount d w x J ≤ S + (T - q * N) := by
    unfold wordCount
    have hsplit : (Icc J (2 * J - d)).filter P ⊆ U.filter P ∪ (Icc J (2 * J - d) \ U) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      by_cases hpU : p ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpU, hp.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hp.1, hpU⟩)
    refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
    rw [hSU, Finset.card_sdiff_of_subset hUsub, hcardIcc, hcardU]
  have hqN : q * N ≤ T := by
    have := Finset.card_le_card hUsub
    rw [hcardU, hcardIcc] at this
    exact this
  -- the bound for `S`
  have hSdev : |(S : ℝ) - q * N / 10 ^ d| ≤ θ * (q * N) := by
    have : (S : ℝ) - q * N / 10 ^ d = ∑ i ∈ range q,
        ((blockCount d w (x / 10 ^ (J + i * m) % 10 ^ m) N : ℝ) - N / 10 ^ d) := by
      rw [Finset.sum_sub_distrib, hS]
      push_cast
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range q, |(blockCount d w (x / 10 ^ (J + i * m) % 10 ^ m) N : ℝ) - N / 10 ^ d|
        ≤ ∑ _i ∈ range q, θ * N := Finset.sum_le_sum fun i hi =>
          hgood i (Finset.mem_range.1 hi) w hw
      _ = θ * (q * N) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hT0 : (0 : ℝ) < T := by
    have : 1 ≤ T := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) ≤ 1 / 10 ^ d := by positivity
  have hp1 : (1 : ℝ) / 10 ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hqNr : ((q * N : ℕ) : ℝ) ≤ T := by exact_mod_cast hqN
  have hlowr : (S : ℝ) ≤ wordCount d w x J := by exact_mod_cast hlow
  have hupr : (wordCount d w x J : ℝ) ≤ S + ((T - q * N : ℕ) : ℝ) := by exact_mod_cast hup
  have hcast : ((T - q * N : ℕ) : ℝ) = T - (q * N : ℕ) := by rw [Nat.cast_sub hqN]
  rw [hcast] at hupr ⊢
  push_cast at hSdev hqNr hupr ⊢
  set W := (wordCount d w x J : ℝ) with hW
  set p := (1 : ℝ) / 10 ^ d with hpdef
  have hqN0 : (0 : ℝ) ≤ q * N := by positivity
  have hSdev' : |(S : ℝ) - p * (q * N)| ≤ θ * (q * N) := by
    have e : (q : ℝ) * N / 10 ^ d = p * (q * N) := by rw [hpdef]; ring
    rw [← e]; exact hSdev
  have h1 : θ * ((q : ℝ) * N) ≤ θ * T := mul_le_mul_of_nonneg_left hqNr hθ
  have h2 : p * ((T : ℝ) - q * N) ≤ T - q * N := mul_le_of_le_one_left (by linarith) hp1
  have key : |W - p * T| ≤ θ * T + (T - q * N) := by
    rw [abs_le] at hSdev' ⊢
    constructor
    · nlinarith
    · nlinarith
  have e1 : W / T - p = (W - p * T) / T := by field_simp
  rw [e1, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
  have e2 : (θ + ((T : ℝ) - q * N) / T) * T = θ * T + (T - q * N) := by field_simp
  rw [e2]
  exact key

/-- The words of length `m` with a deviating count. -/
noncomputable def badWords (d w m : ℕ) (θ : ℝ) : Finset ℕ :=
  (range (10 ^ m)).filter (fun y => θ * (m - d + 1 : ℕ) <
    |(blockCount d w y (m - d + 1) : ℝ) - (m - d + 1 : ℕ) / 10 ^ d|)

/-- **The union bound along a progression.** -/
theorem prog_bad_le {n₀ P M J m d q : ℕ} {θ : ℝ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (hqJ : q * m ≤ J) (hm1 : 1 ≤ m) (hn₀ : 2 * J ≤ n₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (Dm : ℝ) (B : ℕ → ℕ → ℝ)
    (hB : ∀ i < q, ∀ v < J + (i + 1) * m, ∀ t', ¬ 5 ∣ t' →
      ‖∑ h ∈ range M, ex ((5 ^ v * t' * 2 ^ (n₀ - (J + (i + 1) * m) + P * h) : ℕ) /
        5 ^ (J + (i + 1) * m))‖ ≤ B i v)
    (hD : ∀ i < q, (1 + 2 * ((J + (i + 1) * m : ℕ) : ℝ)) *
      ∑ v ∈ range (J + (i + 1) * m), B i v / 5 ^ v ≤ Dm) :
    (((range M).filter (fun h => ∃ i < q, ∃ w < 10 ^ d,
        2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card : ℝ) ≤
      q * 10 ^ d * (2 * d * 10 ^ m * Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4))) *
        (M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm) := by
  classical
  set e := Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4)) with he
  have hsub : (range M).filter (fun h => ∃ i < q, ∃ w < 10 ^ d,
        2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ) ⊆
      (range q).biUnion (fun i => (range (10 ^ d)).biUnion (fun w => (range M).filter
        (fun h => 2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ))) := by
    intro h hh
    simp only [Finset.mem_filter] at hh
    obtain ⟨hM, i, hi, w, hw, hbad⟩ := hh
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨i, hi, w, hw, Finset.mem_range.1 hM, hbad⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
  have hcr : (((range M).filter (fun h => ∃ i < q, ∃ w < 10 ^ d,
        2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card : ℝ) ≤
      ∑ i ∈ range q, ∑ w ∈ range (10 ^ d), (((range M).filter
        (fun h => 2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card : ℝ) := by
    exact_mod_cast hc
  refine hcr.trans ?_
  have hterm : ∀ i ∈ range q, ∀ w ∈ range (10 ^ d), (((range M).filter
      (fun h => 2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card : ℝ) ≤
      (2 * d * 10 ^ m * e) * (M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm) := by
    intro i hi w hw
    rw [Finset.mem_range] at hi hw
    set j := J + (i + 1) * m with hj
    have hjm : j - m = J + i * m := by rw [hj]; ring_nf; omega
    have hbd := block_dist (n₀ := n₀) (P := P) (M := M) (j := j) (m := m)
      (by rw [hj]; nlinarith) (by rw [hj]; nlinarith)
      (by
        have : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
        rw [hj]; omega)
      (B i) (hB i hi) (badWords d w m θ) (Finset.filter_subset _ _)
    rw [hjm] at hbd
    have hW : ((badWords d w m θ).card : ℝ) ≤ 2 * d * 10 ^ m * e := by
      unfold badWords
      exact block_tail hd hw (by omega) hθ0 hθ1
    have h5 : (1 : ℝ) / 5 ^ j ≤ 1 / 5 ^ J := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by rw [hj]; omega)
    have hDi := hD i hi
    refine hbd.trans ?_
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hinner : (M : ℝ) * (1 / 10 ^ m + 1 / 5 ^ j) + (1 + 2 * (j : ℝ)) *
        ∑ v ∈ range j, B i v / 5 ^ v ≤ M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm := by
      have : (M : ℝ) * (1 / 10 ^ m + 1 / 5 ^ j) ≤ M * (1 / 10 ^ m + 1 / 5 ^ J) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      linarith
    have hB0 : ∀ v ∈ range j, 0 ≤ B i v / 5 ^ v := fun v hv =>
      div_nonneg ((norm_nonneg _).trans (hB i hi v (Finset.mem_range.1 hv) 1 (by norm_num)))
        (by positivity)
    have hpos : (0 : ℝ) ≤ M * (1 / 10 ^ m + 1 / 5 ^ j) + (1 + 2 * (j : ℝ)) *
        ∑ v ∈ range j, B i v / 5 ^ v := by
      have := Finset.sum_nonneg hB0
      positivity
    calc ((badWords d w m θ).card : ℝ) * (M * (1 / 10 ^ m + 1 / 5 ^ j) +
          (1 + 2 * (j : ℝ)) * ∑ v ∈ range j, B i v / 5 ^ v)
        ≤ (2 * d * 10 ^ m * e) * (M * (1 / 10 ^ m + 1 / 5 ^ j) +
            (1 + 2 * (j : ℝ)) * ∑ v ∈ range j, B i v / 5 ^ v) :=
          mul_le_mul_of_nonneg_right hW hpos
      _ ≤ (2 * d * 10 ^ m * e) * (M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
  calc ∑ i ∈ range q, ∑ w ∈ range (10 ^ d), (((range M).filter
        (fun h => 2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card : ℝ)
      ≤ ∑ _i ∈ range q, ∑ _w ∈ range (10 ^ d),
          (2 * d * 10 ^ m * e) * (M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun w hw => hterm i hi w hw
    _ = q * 10 ^ d * (2 * d * 10 ^ m * e) * (M * (1 / 10 ^ m + 1 / 5 ^ J) + Dm) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end ZeroFreePowers
