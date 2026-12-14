import ZeroFreePowers.Sec6RunPre

/-!
# Corollary 6.7, part B: the independent model

`runInd J t S = ∏_{s < J} (1/10) ∑_{x < 10} hRun t S s x` is the probability, for independent
uniform digits, that every `q ∈ S` is a start of `t` zeros.

* `runInd_eq_zero`: it vanishes unless the starts are spread out (`Spread t S`: distinct starts
  differ by more than `t`).
* `runInd_spread`: for spread starts it is `10^(-t|S|) (9/10)^|S \ {0}|`.
* `card_not_spread_le`: at most `n t C(n, m - 2)` of the `m`-subsets of an `n`-set are not spread.
-/

namespace ZeroFreePowers

open Finset

/-- The probability that every `q ∈ S` is a start, for independent uniform digits. -/
noncomputable def runInd (J t : ℕ) (S : Finset ℕ) : ℝ :=
  ∏ s ∈ range J, ((1 / 10) * ∑ x ∈ range 10, hRun t S s x)

/-- Distinct starts differ by more than `t`. -/
def Spread (t : ℕ) (S : Finset ℕ) : Prop := ∀ q ∈ S, ∀ q' ∈ S, q < q' → q + t < q'

instance (t : ℕ) (S : Finset ℕ) : Decidable (Spread t S) := by
  unfold Spread
  infer_instance

lemma factor_hRun (t : ℕ) (S : Finset ℕ) (s : ℕ) :
    (1 / 10 : ℝ) * ∑ x ∈ range 10, hRun t S s x =
      if InRun t S s then (if s + 1 ∈ S then 0 else 1 / 10)
      else (if s + 1 ∈ S then 9 / 10 else 1) := by
  unfold hRun
  by_cases h1 : InRun t S s <;> by_cases h2 : s + 1 ∈ S <;>
    (simp [h1, h2, Finset.sum_range_succ]; try norm_num)

lemma runInd_nonneg (J t : ℕ) (S : Finset ℕ) : 0 ≤ runInd J t S := by
  unfold runInd
  apply Finset.prod_nonneg
  intro s _
  rw [factor_hRun]
  split_ifs <;> norm_num

lemma runInd_eq_zero {J t : ℕ} {S : Finset ℕ} (hS : ∀ q ∈ S, q + t ≤ J) (h : ¬ Spread t S) :
    runInd J t S = 0 := by
  unfold Spread at h
  push Not at h
  obtain ⟨q, hq, q', hq', hlt, hle⟩ := h
  unfold runInd
  apply Finset.prod_eq_zero (i := q' - 1)
  · rw [Finset.mem_range]
    have := hS q' hq'
    omega
  · rw [factor_hRun, if_pos ⟨q, hq, by omega, by omega⟩, if_pos (by rw [show q' - 1 + 1 = q' by omega]; exact hq')]

/-- **The probability for spread starts.** -/
lemma runInd_spread {J t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ} (hS : ∀ q ∈ S, q + t ≤ J)
    (h : Spread t S) :
    runInd J t S = (1 / 10 : ℝ) ^ (t * S.card) * (9 / 10) ^ (S.erase 0).card := by
  classical
  set R := S.biUnion (fun q => Ico q (q + t)) with hR
  set Pre := (S.erase 0).image (fun q => q - 1) with hPre
  have hRmem : ∀ s, InRun t S s ↔ s ∈ R := by
    intro s
    unfold InRun
    rw [hR, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, h1, h2⟩; exact ⟨q, hq, Finset.mem_Ico.2 ⟨h1, h2⟩⟩
    · rintro ⟨q, hq, hs⟩; exact ⟨q, hq, (Finset.mem_Ico.1 hs).1, (Finset.mem_Ico.1 hs).2⟩
  have hPmem : ∀ s, s + 1 ∈ S ↔ s ∈ Pre := by
    intro s
    rw [hPre, Finset.mem_image]
    constructor
    · intro hs
      exact ⟨s + 1, Finset.mem_erase.2 ⟨by omega, hs⟩, by omega⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq0, hqS⟩ := Finset.mem_erase.1 hq
      rw [show q - 1 + 1 = q by omega]
      exact hqS
  have hdisj : ∀ s, s ∈ R → s ∉ Pre := by
    intro s hsR hsP
    rw [← hRmem] at hsR
    rw [← hPmem] at hsP
    obtain ⟨q, hq, h1, h2⟩ := hsR
    rcases lt_trichotomy q (s + 1) with hlt | heq | hgt
    · have := h q hq (s + 1) hsP hlt
      omega
    · omega
    · omega
  have hRsub : R ⊆ range J := by
    intro s hs
    rw [← hRmem] at hs
    obtain ⟨q, hq, _, h2⟩ := hs
    have := hS q hq
    exact Finset.mem_range.2 (by omega)
  have hPsub : Pre ⊆ range J := by
    intro s hs
    rw [← hPmem] at hs
    have := hS (s + 1) hs
    exact Finset.mem_range.2 (by omega)
  have hfac : ∀ s, (1 / 10 : ℝ) * ∑ x ∈ range 10, hRun t S s x =
      (if s ∈ R then 1 / 10 else 1) * (if s ∈ Pre then 9 / 10 else 1) := by
    intro s
    rw [factor_hRun]
    by_cases h1 : s ∈ R
    · have h1' : InRun t S s := (hRmem s).2 h1
      have h2' : ¬ (s + 1 ∈ S) := fun h => hdisj s h1 ((hPmem s).1 h)
      rw [if_pos h1', if_neg h2', if_pos h1, if_neg (hdisj s h1)]
      norm_num
    · have h1' : ¬ InRun t S s := fun h => h1 ((hRmem s).1 h)
      rw [if_neg h1', if_neg h1, one_mul]
      by_cases h2 : s ∈ Pre
      · rw [if_pos ((hPmem s).2 h2), if_pos h2]
      · rw [if_neg (fun h => h2 ((hPmem s).1 h)), if_neg h2]
  unfold runInd
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.prod_const,
    Finset.prod_const, Finset.inter_eq_right.2 hRsub, Finset.inter_eq_right.2 hPsub]
  have hRcard : R.card = t * S.card := by
    rw [hR, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => Nat.card_Ico q (q + t))]
      simp only [Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul]
      ring
    · intro q hq q' hq' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs hs'
      rw [Finset.mem_Ico] at hs hs'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h q hq q' hq' hlt; omega
      · have := h q' hq' q hq hgt; omega
  have hPcard : Pre.card = (S.erase 0).card := by
    rw [hPre, Finset.card_image_of_injOn]
    intro q hq q' hq' heq
    have h1 := (Finset.mem_erase.1 hq).1
    have h2 := (Finset.mem_erase.1 hq').1
    simp only at heq
    omega
  rw [hRcard, hPcard]

/-- **Few `m`-subsets are not spread.** -/
lemma card_not_spread_le (X : Finset ℕ) (t m : ℕ) :
    ((X.powersetCard m).filter (fun S => ¬ Spread t S)).card ≤
      X.card * t * (X.card.choose (m - 2)) := by
  classical
  have hsub : (X.powersetCard m).filter (fun S => ¬ Spread t S) ⊆
      X.biUnion (fun q => (range t).biUnion (fun i =>
        (X.powersetCard m).filter (fun S => q ∈ S ∧ q + i + 1 ∈ S))) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hSX := (Finset.mem_powersetCard.1 hS.1).1
    unfold Spread at hS
    push Not at hS
    obtain ⟨q, hq, q', hq', hlt, hle⟩ := hS.2
    rw [Finset.mem_biUnion]
    refine ⟨q, hSX hq, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨q' - q - 1, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨hS.1, hq, ?_⟩⟩
    rwa [show q + (q' - q - 1) + 1 = q' by omega]
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  have hpair : ∀ q i, ((X.powersetCard m).filter (fun S => q ∈ S ∧ q + i + 1 ∈ S)).card ≤
      X.card.choose (m - 2) := by
    intro q i
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun S => (S.erase q).erase (q + i + 1))
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨(Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, hS.2.2⟩),
        Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S hS S' hS' heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS hS'
      simp only at heq
      have e1 : S = insert q (insert (q + i + 1) ((S.erase q).erase (q + i + 1))) := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨by omega, hS.2.2⟩), Finset.insert_erase hS.2.1]
      have e2 : S' = insert q (insert (q + i + 1) ((S'.erase q).erase (q + i + 1))) := by
        rw [Finset.insert_erase (Finset.mem_erase.2 ⟨by omega, hS'.2.2⟩), Finset.insert_erase hS'.2.1]
      rw [e1, e2, heq]
  calc ∑ q ∈ X, ((range t).biUnion (fun i =>
        (X.powersetCard m).filter (fun S => q ∈ S ∧ q + i + 1 ∈ S))).card
      ≤ ∑ _q ∈ X, ∑ _i ∈ range t, X.card.choose (m - 2) := by
        apply Finset.sum_le_sum
        intro q _
        exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => hpair q i)
    _ = X.card * t * X.card.choose (m - 2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul]
        ring

end ZeroFreePowers
