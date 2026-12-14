import ZeroFreePowers.Sec6Gauss

/-!
# Corollary 6.8: one prescribed ending

Fix a width `m` and a residue `W` modulo `10^m`. `group m W N₀ X` is the set of exponents in
`[N₀, N₀ + X)` whose power of two ends in `W`. An ancestor ending supplied by Theorem 3.4,
followed by one of the 25 two-digit extensions of Proposition 4.1, is such a condition with width
`m + 2`; for `N₀ ≥ m` the group is a union of classes modulo `P_k` (Lemma 2.1).

* `cor_6_8_freq`: outside a fraction `O(exp(-c L^(2ε)))` of the group, every digit, in particular
  the zero, has frequency within `δ` of `1/10` in the remote window.
* `cor_6_8_gaussian`: the standardized zero count on the group converges in distribution to
  `N(0, 1)`.
-/

namespace ZeroFreePowers

open Finset MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

/-- The exponents in `[N₀, N₀ + X)` whose power of two ends in `W` (width `m`). -/
def group (m W N₀ X : ℕ) : Finset ℕ := (Ico N₀ (N₀ + X)).filter (fun n => 2 ^ n % 10 ^ m = W)

lemma period_dvd_period {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) : period m ∣ period k := by
  unfold period
  exact Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 5 (by omega))

/-- A fiber of the group modulo `P` is empty or a whole class. -/
lemma group_fiber {m W N₀ X P : ℕ} (hm : 1 ≤ m) (hN₀ : m ≤ N₀) (hP : period m ∣ P) (a : ℕ)
    (h : ((group m W N₀ X).filter (fun n => n % P = a % P)).Nonempty) :
    (group m W N₀ X).filter (fun n => n % P = a % P) =
      (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) := by
  obtain ⟨n₁, hn₁⟩ := h
  simp only [group, Finset.mem_filter, Finset.mem_Ico] at hn₁
  ext n
  simp only [group, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [← hn₁.1.2]
    apply (two_pow_mod_eq_iff hm (by omega) (by omega)).2
    exact Nat.ModEq.of_dvd hP (h3.trans hn₁.2.symm)

/-- The group splits into its fibers modulo `P`. -/
lemma group_sum_fibers {m W N₀ X P : ℕ} (hP : 0 < P) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ n ∈ group m W N₀ X, f n =
      ∑ a ∈ range P, ∑ n ∈ (group m W N₀ X).filter (fun n => n % P = a % P), f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % P) (t := range P)
    (fun n _ => Finset.mem_range.2 (Nat.mod_lt _ hP))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Nat.mod_eq_of_lt (Finset.mem_range.1 ha)]

/-- **Bad exponents in the group, from bad exponents in each class.** -/
lemma group_bad_le {m W N₀ X P : ℕ} (hm : 1 ≤ m) (hN₀ : m ≤ N₀) (hPm : period m ∣ P)
    (hP : 0 < P) (bad : ℕ → Prop) [DecidablePred bad] {B : ℝ}
    (hcl : ∀ a, (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ bad n)).card : ℝ) ≤
      B * ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card) :
    (((group m W N₀ X).filter bad).card : ℝ) ≤ B * (group m W N₀ X).card := by
  classical
  have hfib : ∀ s : Finset ℕ, s.card = ∑ a ∈ range P, (s.filter (fun n => n % P = a % P)).card := by
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => n % P) (t := range P)
      (fun n _ => Finset.mem_range.2 (Nat.mod_lt _ hP))]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 ha)]
  have h1 : (((group m W N₀ X).filter bad).card : ℝ) = ∑ a ∈ range P,
      (((((group m W N₀ X).filter (fun n => n % P = a % P)).filter bad).card : ℕ) : ℝ) := by
    rw [hfib]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    tauto
  have h2 : ((group m W N₀ X).card : ℝ) = ∑ a ∈ range P,
      ((((group m W N₀ X).filter (fun n => n % P = a % P)).card : ℕ) : ℝ) := by
    rw [hfib]
    push_cast
    rfl
  rw [h1, h2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases hne : ((group m W N₀ X).filter (fun n => n % P = a % P)).Nonempty
  · rw [group_fiber hm hN₀ hPm a hne]
    have e : ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).filter bad =
        (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ bad n) := by
      rw [Finset.filter_filter]
    rw [e]
    exact hcl a
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

set_option maxHeartbeats 2000000 in
/-- **Corollary 6.8, the digit frequencies**, from Lemma 6.4. -/
theorem cor_6_8_freq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m W : ℕ) (hm : 1 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ : ℕ, m ≤ N₀ →
      (((group m W N₀ X).filter
          (fun n => ¬ GoodWindow 1 δ ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ (2 ^ n))).card : ℝ) ≤
        C * Real.exp (-(c * L5 X ^ (2 * ε))) * (group m W N₀ X).card := by
  obtain ⟨A₀, c, C, hc, X₁, h61⟩ := thm_6_1 hκ0 hκ1 h64 (le_refl 1) hδ0 hδ1
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set K := (2 / c) ^ ⌈3 / (4 * ε)⌉₊ * (⌈3 / (4 * ε)⌉₊).factorial with hK
  have hK0 : 0 ≤ K := by positivity
  set A₂ := max A₀ 1 with hA₂
  set Lt := max (max 1 (A₂ ^ (1 / (1 / 2 - ε)))) ((m + 1) / κ) with hLt
  refine ⟨c / 2, C' * K, by positivity, max X₁ ⌈(5 : ℝ) ^ Lt⌉₊, fun X hX N₀ hN₀ => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ Lt ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  set L := L5 X with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hLt'
  obtain ⟨hAL1, hLA2, -, hAsq, hJ32, -⟩ := L_facts hε0 hε1 hL1
  set A := L ^ ((1 : ℝ) / 2 - ε) with hA
  have hA2A : A₂ ≤ A :=
    le_rpow_of_rpow_inv_le (show (0 : ℝ) < 1 / 2 - ε by linarith) (by positivity)
      (le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hLt')
  have hA0 : A₀ ≤ A := le_trans (le_max_left _ _) hA2A
  set J := ⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ with hJdef
  have hJOf : JOf A X = J := by
    unfold JOf
    rw [← hLdef, hAL1]
  have hcU : c * L5 X / A ^ 2 = c * L ^ (2 * ε) := by
    show c * L / A ^ 2 = c * L ^ (2 * ε)
    rw [mul_div_assoc, hLA2]
  -- `k ≥ m`
  have hkm : m ≤ kOf κ X := by
    unfold kOf
    apply Nat.le_floor
    have h1 : ((m : ℝ) + 1) / κ ≤ L := le_trans (le_max_right _ _) hLt'
    rw [div_le_iff₀ hκ0] at h1
    rw [← hLdef]
    linarith
  -- the bound in each class
  have hJexp : C * (J : ℝ) * Real.exp (-(c * L ^ (2 * ε))) ≤
      C' * K * Real.exp (-(c / 2 * L ^ (2 * ε))) := by
    have h := pow_mul_exp_le hL1 hc hε0
    have hJL : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2) := (Nat.floor_le (by positivity)).trans hJ32
    have hE0 : 0 ≤ Real.exp (-(c * L ^ (2 * ε))) := (Real.exp_pos _).le
    calc C * (J : ℝ) * Real.exp (-(c * L ^ (2 * ε)))
        ≤ C' * (L ^ ((3 : ℝ) / 2) * Real.exp (-(c * L ^ (2 * ε)))) := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hJL hE0)
            (by positivity) hC'0
      _ ≤ C' * (K * Real.exp (-(c / 2 * L ^ (2 * ε)))) := mul_le_mul_of_nonneg_left h hC'0
      _ = C' * K * Real.exp (-(c / 2 * L ^ (2 * ε))) := by ring
  apply group_bad_le hm hN₀ (period_dvd_period hm hkm) (by have := one_le_period (kOf κ X); omega)
  intro a
  have h := h61 X hX1 A hA0 hAsq N₀ a
  rw [hJOf, hcU] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hJexp (Nat.cast_nonneg _)

/-- **The characteristic function on the group converges uniformly.** -/
theorem charFun_group_uniform {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m W : ℕ) (hm : 1 ≤ m) (t : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ : ℕ, m ≤ N₀ → (group m W N₀ X).Nonempty →
      ‖charFun (lawOn (group m W N₀ X) (Zst ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊)) t -
        Complex.exp (-(t : ℂ) ^ 2 / 2)‖ < ε' := by
  obtain ⟨X₁, hX₁⟩ := charFun_classLaw_uniform hκ0 hκ1 h64 hε0 hε1 t (show 0 < ε' / 2 by positivity)
  set Lt := max 1 ((m + 1) / κ) with hLt
  refine ⟨max X₁ ⌈(5 : ℝ) ^ Lt⌉₊, fun X hX N₀ hN₀ hne => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ Lt ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hkm : m ≤ kOf κ X := by
    unfold kOf
    apply Nat.le_floor
    have h1 : ((m : ℝ) + 1) / κ ≤ L5 X := le_trans (le_max_right _ _) hLt'
    rw [div_le_iff₀ hκ0] at h1
    linarith
  set P := period (kOf κ X) with hP
  have hP0 : 0 < P := by have := one_le_period (kOf κ X); omega
  have hPm : period m ∣ P := period_dvd_period hm hkm
  set G := group m W N₀ X with hG
  set J := ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ with hJ
  set g := Complex.exp (-(t : ℂ) ^ 2 / 2) with hg
  set e : ℕ → ℂ := fun n => Complex.exp (t * Zst J n * I) with he
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hne.card_pos
  rw [charFun_lawOn]
  -- each fiber
  have hfib : ∀ a ∈ range P, ‖∑ n ∈ G.filter (fun n => n % P = a % P), e n -
      ((G.filter (fun n => n % P = a % P)).card : ℂ) * g‖ ≤
      (ε' / 2) * (G.filter (fun n => n % P = a % P)).card := by
    intro a _
    by_cases hF : (G.filter (fun n => n % P = a % P)).Nonempty
    · have hFeq := group_fiber hm hN₀ hPm a hF
      have hcl := hX₁ X hX1 N₀ a
      have hCne : ((Ico N₀ (N₀ + X)).filter
          (fun n => n % period (kOf κ X) = a % period (kOf κ X))).Nonempty := by
        rw [← hFeq]; exact hF
      rw [classLaw_eq (κ := κ) (ε := ε) hCne, charFun_lawOn] at hcl
      rw [hFeq]
      set F := (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) with hFdef
      have hFpos : (0 : ℝ) < F.card := by rw [← hFeq]; exact_mod_cast hF.card_pos
      have e1 : ∑ n ∈ F, e n - (F.card : ℂ) * g =
          (F.card : ℂ) * ((1 / F.card : ℂ) * ∑ n ∈ F, e n - g) := by
        have : (F.card : ℂ) ≠ 0 := by exact_mod_cast hFpos.ne'
        field_simp
      rw [e1, norm_mul, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right hcl.le (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      rw [hF]
      simp
  have hsum : (1 / G.card : ℂ) * ∑ n ∈ G, e n - g =
      (1 / G.card : ℂ) * ∑ a ∈ range P, (∑ n ∈ G.filter (fun n => n % P = a % P), e n -
        ((G.filter (fun n => n % P = a % P)).card : ℂ) * g) := by
    have hcard : (G.card : ℂ) = ∑ a ∈ range P, ((G.filter (fun n => n % P = a % P)).card : ℂ) := by
      have := group_sum_fibers (m := m) (W := W) (N₀ := N₀) (X := X) hP0 (fun _ => (1 : ℂ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      exact this
    have hG0 : (G.card : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hcard, ← group_sum_fibers hP0]
    field_simp
    rfl
  have hcard' : (G.card : ℝ) = ∑ a ∈ range P, ((G.filter (fun n => n % P = a % P)).card : ℝ) := by
    have := group_sum_fibers (m := m) (W := W) (N₀ := N₀) (X := X) hP0 (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  rw [hsum, norm_mul]
  have hn : ‖(1 / G.card : ℂ)‖ = 1 / G.card := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hn]
  calc 1 / (G.card : ℝ) * ‖∑ a ∈ range P, (∑ n ∈ G.filter (fun n => n % P = a % P), e n -
        ((G.filter (fun n => n % P = a % P)).card : ℂ) * g)‖
      ≤ 1 / (G.card : ℝ) * ∑ a ∈ range P,
          (ε' / 2) * (G.filter (fun n => n % P = a % P)).card :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hfib)) (by positivity)
    _ = ε' / 2 := by
        rw [← Finset.mul_sum, ← hcard']
        field_simp
    _ < ε' := by linarith

/-- The law of the standardized zero count on the group (a Dirac mass if it is empty). -/
noncomputable def groupLaw (ε : ℝ) (m W X N₀ : ℕ) : ProbabilityMeasure ℝ :=
  if h : (group m W N₀ X).Nonempty
  then mkPM (lawOn _ (Zst ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊)) (isProb_lawOn _ h)
  else mkPM (Measure.dirac 0) inferInstance

lemma groupLaw_eq {ε : ℝ} {m W X N₀ : ℕ} (h : (group m W N₀ X).Nonempty) :
    ((groupLaw ε m W X N₀ : ProbabilityMeasure ℝ) : Measure ℝ) =
      lawOn (group m W N₀ X) (Zst ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊) := by
  unfold groupLaw
  simp only [dif_pos h]
  rfl

/-- An attained ending occurs in every long enough interval above the cutoff. -/
lemma group_nonempty {m W N₀ X : ℕ} (hm : 1 ≤ m) (hN₀ : m ≤ N₀)
    (hW : ∃ n₀, m ≤ n₀ ∧ 2 ^ n₀ % 10 ^ m = W) (hX : 2 * period m ≤ X) :
    (group m W N₀ X).Nonempty := by
  obtain ⟨n₀, hn₀, hW⟩ := hW
  have hP1 := one_le_period m
  obtain ⟨n₁, M, -, -, hMl, hin, -⟩ :=
    class_param (N₀ := N₀) (X := X) (a := n₀) (B₀ := 0) hP1
  have hPr : (0 : ℝ) < period m := by exact_mod_cast (show 0 < period m by omega)
  have hM : (1 : ℝ) ≤ M := by
    have h2 : (2 : ℝ) ≤ X / period m := by
      rw [le_div_iff₀ hPr]
      exact_mod_cast hX
    simp at hMl
    linarith
  have hM0 : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have h1 := hin 0 hM0
  simp only [mul_zero, add_zero, Finset.mem_filter, Finset.mem_Ico] at h1
  refine ⟨n₁, ?_⟩
  simp only [group, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨h1.1, ?_⟩
  rw [← hW]
  exact (two_pow_mod_eq_iff hm (by omega) hn₀).2 h1.2

/-- **Corollary 6.8, the Gaussian limit**, from Lemma 6.4. -/
theorem cor_6_8_gaussian {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m W : ℕ) (hm : 1 ≤ m)
    (hW : ∃ n₀, m ≤ n₀ ∧ 2 ^ n₀ % 10 ^ m = W) (Xs N₀s : ℕ → ℕ) (hX : Tendsto Xs atTop atTop)
    (hN : ∀ j, m ≤ N₀s j) :
    Tendsto (fun j => groupLaw ε m W (Xs j) (N₀s j)) atTop (𝓝 stdGauss) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hgt : charFun ((stdGauss : ProbabilityMeasure ℝ) : Measure ℝ) t =
      Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    show charFun (gaussianReal 0 1) t = _
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hgt, Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨X₀, hX₀⟩ := charFun_group_uniform hκ0 hκ1 h64 hε0 hε1 m W hm t hε'
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((tendsto_atTop.1 hX) (max X₀ (2 * period m)))
  refine ⟨j₀, fun j hj => ?_⟩
  have hXj := hj₀ j hj
  have hne := group_nonempty hm (hN j) hW (le_trans (le_max_right _ _) hXj)
  rw [dist_eq_norm, groupLaw_eq hne]
  exact hX₀ (Xs j) (le_trans (le_max_left _ _) hXj) (N₀s j) (hN j) hne

end ZeroFreePowers
