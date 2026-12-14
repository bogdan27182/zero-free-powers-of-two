import ZeroFreePowers.Sec6Cor68

/-!
# Corollary 6.7, part A: runs of zeros as product events

Positions in the remote window are counted from `0` (the digit at place `J + s` of `2^n`).

* `prod_compare`: a product of bounded factors, one per position, that differ from `1` at few
  positions, has class average close to its value for independent uniform digits.
* `StartEv t d q`: `t` zeros start at `q` and position `q - 1` (if any) is nonzero.
  `hasZeroRun_iff`: a run of `t` zeros exists iff some start event occurs.
* `bonf_upper`, `bonf_lower`: the Bonferroni inequalities for `[v = 0]`.
* `hRun t S`: the factors whose product over the window is the indicator that every
  `q ∈ S` is a start (`prod_hRun`).
-/

namespace ZeroFreePowers

open Finset

/-- **Product events against the independent model.** -/
lemma prod_compare {J : ℕ} (C : Finset ℕ) (h : ℕ → ℕ → ℝ) (P : Finset ℕ) (hP : P ⊆ range J)
    (hh : ∀ s x, |h s x| ≤ 1) (hone : ∀ s ∉ P, ∀ x, h s x = 1) {B : ℝ}
    (h65 : ∀ p : Fin P.card → ℕ, Function.Injective p → (∀ i, J ≤ p i ∧ p i < 2 * J) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin P.card => range 10),
        |((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ P.card| ≤
          B) :
    |∑ n ∈ C, ∏ s ∈ range J, h s (digit (2 ^ n) (J + s)) -
        C.card * ∏ s ∈ range J, ((1 / 10) * ∑ x ∈ range 10, h s x)| ≤ B := by
  classical
  set e := P.equivFin with he
  set pos : Fin P.card → ℕ := fun i => ((e.symm i : P) : ℕ) with hpos
  have hposP : ∀ i, pos i ∈ P := fun i => (e.symm i).property
  have hposinj : Function.Injective pos := by
    intro i i' hii
    exact e.symm.injective (Subtype.ext hii)
  have hpinj : Function.Injective (fun i => J + pos i) := by
    intro i i' hii
    exact hposinj (by simpa using hii)
  have hpw : ∀ i, J ≤ J + pos i ∧ J + pos i < 2 * J := by
    intro i
    have := Finset.mem_range.1 (hP (hposP i))
    omega
  have hreindex : ∀ g : ℕ → ℝ, (∀ s ∉ P, g s = 1) →
      ∏ s ∈ range J, g s = ∏ i : Fin P.card, g (pos i) := by
    intro g hg
    rw [← Finset.prod_subset hP (fun s _ hs => hg s hs), ← Finset.prod_coe_sort P g,
      ← e.symm.prod_comp]
  have htv := tv_bound (fun i => J + pos i) C (fun c => ∏ i : Fin P.card, h (pos i) (c i)) (by
    intro c _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hh _ _))
  have hcl : ∑ n ∈ C, ∏ s ∈ range J, h s (digit (2 ^ n) (J + s)) =
      ∑ n ∈ C, (fun c : Fin P.card → ℕ => ∏ i : Fin P.card, h (pos i) (c i))
        (fun i => digit (2 ^ n) (J + pos i)) := by
    apply Finset.sum_congr rfl
    intro n _
    exact hreindex (fun s => h s (digit (2 ^ n) (J + s))) (fun s hs => hone s hs _)
  have hun : ∏ s ∈ range J, ((1 / 10) * ∑ x ∈ range 10, h s x) =
      (1 / 10 ^ P.card : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin P.card => range 10),
        ∏ i : Fin P.card, h (pos i) (c i) := by
    rw [hreindex (fun s => (1 / 10) * ∑ x ∈ range 10, h s x) (by
      intro s hs
      simp only [hone s hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_num)]
    rw [← Finset.prod_univ_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_div_pow]
  rw [hcl, hun]
  have key : ∑ n ∈ C, (fun c : Fin P.card → ℕ => ∏ i : Fin P.card, h (pos i) (c i))
        (fun i => digit (2 ^ n) (J + pos i)) -
      C.card * ((1 / 10 ^ P.card : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin P.card => range 10),
        ∏ i : Fin P.card, h (pos i) (c i)) =
      ∑ n ∈ C, (fun c : Fin P.card → ℕ => ∏ i : Fin P.card, h (pos i) (c i))
        (fun i => digit (2 ^ n) (J + pos i)) -
      (C.card / 10 ^ P.card : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin P.card => range 10),
        ∏ i : Fin P.card, h (pos i) (c i) := by ring
  rw [key]
  exact htv.trans (h65 _ hpinj hpw)

/-- `t` zeros start at `q`, and the digit below (if any) is nonzero. -/
def StartEv (t : ℕ) (d : ℕ → ℕ) (q : ℕ) : Prop :=
  (∀ i < t, d (q + i) = 0) ∧ (q = 0 ∨ d (q - 1) ≠ 0)

instance (t : ℕ) (d : ℕ → ℕ) : DecidablePred (StartEv t d) := by
  unfold StartEv
  infer_instance

/-- Some `t` consecutive zeros among positions `0, …, J - 1`. -/
def HasZeroRun (J t : ℕ) (d : ℕ → ℕ) : Prop := ∃ q, q + t ≤ J ∧ ∀ i < t, d (q + i) = 0

/-- **Runs and start events.** -/
lemma hasZeroRun_iff (J t : ℕ) (d : ℕ → ℕ) :
    HasZeroRun J t d ↔ ((range (J + 1 - t)).filter (StartEv t d)).Nonempty := by
  classical
  constructor
  · intro h
    let q := Nat.find h
    have hq : q + t ≤ J ∧ ∀ i < t, d (q + i) = 0 := Nat.find_spec h
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq.2, ?_⟩⟩
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro hz
      have hmin := Nat.find_min h (show q - 1 < q by omega)
      apply hmin
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0, Nat.add_zero]; exact hz
      · have := hq.2 (i - 1) (by omega)
        rwa [show q + (i - 1) = q - 1 + i by omega] at this
  · rintro ⟨q, hq⟩
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨q, by omega, hq.2.1⟩

lemma bonf_upper (v M : ℕ) :
    (if v = 0 then (1 : ℝ) else 0) ≤ ∑ k ∈ range (2 * M + 1), (-1 : ℝ) ^ k * (v.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos v with h0 | hpos
  · subst h0
    rw [if_pos rfl, Finset.sum_range_succ']
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, v = n + 1 := ⟨v - 1, by omega⟩
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * M)
    have h' : ∑ k ∈ range (2 * M + 1), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) =
        (-1 : ℝ) ^ (2 * M) * (n.choose (2 * M) : ℝ) := by exact_mod_cast h
    rw [if_neg (by omega), h', pow_mul]
    norm_num

lemma bonf_lower (v M : ℕ) :
    ∑ k ∈ range (2 * M + 2), (-1 : ℝ) ^ k * (v.choose k : ℝ) ≤ (if v = 0 then (1 : ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos v with h0 | hpos
  · subst h0
    rw [if_pos rfl, Finset.sum_range_succ']
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, v = n + 1 := ⟨v - 1, by omega⟩
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * M + 1)
    have h' : ∑ k ∈ range (2 * M + 2), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) =
        (-1 : ℝ) ^ (2 * M + 1) * (n.choose (2 * M + 1) : ℝ) := by exact_mod_cast h
    rw [if_neg (by omega), h', pow_succ, pow_mul]
    norm_num

/-- `C(|{q ∈ s : A q}|, m)` counts the `m`-subsets of `s` on which `A` holds. -/
lemma choose_card_filter (s : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] (m : ℕ) :
    (((s.filter A).card.choose m : ℕ) : ℝ) =
      ∑ S ∈ s.powersetCard m, if ∀ q ∈ S, A q then (1 : ℝ) else 0 := by
  rw [← Finset.card_powersetCard, ← Finset.natCast_card_filter]
  congr 2
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun q hq => (h1 hq).1, h2⟩, fun q hq => (h1 hq).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun q hq => ⟨h1 hq, h3 q hq⟩, h2⟩

/-- Position `s` lies in the run of some start in `S`. -/
def InRun (t : ℕ) (S : Finset ℕ) (s : ℕ) : Prop := ∃ q ∈ S, q ≤ s ∧ s < q + t

instance (t : ℕ) (S : Finset ℕ) : DecidablePred (InRun t S) := by
  unfold InRun
  infer_instance

/-- The factor at position `s` for the starts in `S`: a zero is required in the runs and a
nonzero digit just below each start. -/
noncomputable def hRun (t : ℕ) (S : Finset ℕ) (s x : ℕ) : ℝ :=
  (if InRun t S s then (if x = 0 then 1 else 0) else 1) * (if s + 1 ∈ S then (if x = 0 then 0 else 1) else 1)

lemma hRun_eq (t : ℕ) (S : Finset ℕ) (s x : ℕ) :
    hRun t S s x = if (InRun t S s → x = 0) ∧ (s + 1 ∈ S → x ≠ 0) then 1 else 0 := by
  unfold hRun
  by_cases h1 : InRun t S s <;> by_cases h2 : s + 1 ∈ S <;> by_cases h3 : x = 0 <;> simp [h1, h2, h3]

lemma abs_hRun_le (t : ℕ) (S : Finset ℕ) (s x : ℕ) : |hRun t S s x| ≤ 1 := by
  rw [hRun_eq]
  split_ifs <;> norm_num

/-- **The indicator that every `q ∈ S` is a start.** -/
lemma prod_hRun {J t : ℕ} (S : Finset ℕ) (hS : ∀ q ∈ S, q + t ≤ J) (d : ℕ → ℕ) :
    ∏ s ∈ range J, hRun t S s (d s) = if ∀ q ∈ S, StartEv t d q then 1 else 0 := by
  classical
  simp_rw [hRun_eq]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h q hq
    refine ⟨fun i hi => ?_, ?_⟩
    · have hs : q + i ∈ range J := Finset.mem_range.2 (by have := hS q hq; omega)
      exact (h (q + i) hs).1 ⟨q, hq, by omega, by omega⟩
    · by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        have hs : q - 1 ∈ range J := Finset.mem_range.2 (by have := hS q hq; omega)
        exact (h (q - 1) hs).2 (by rw [show q - 1 + 1 = q by omega]; exact hq)
  · intro h s _
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, h1, h2⟩
      have := (h q hq).1 (s - q) (by omega)
      rwa [show q + (s - q) = s by omega] at this
    · intro hs1
      rcases (h (s + 1) hs1).2 with h0 | h0
      · omega
      · simpa using h0

/-- The positions where the factors can differ from `1`. -/
def runSupport (J t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range J).filter (fun s => InRun t S s ∨ s + 1 ∈ S)

lemma hRun_one {J t : ℕ} (S : Finset ℕ) {s : ℕ} (hs : s ∉ runSupport J t S) (hsJ : s < J) (x : ℕ) :
    hRun t S s x = 1 := by
  unfold runSupport at hs
  rw [Finset.mem_filter, not_and] at hs
  have := hs (Finset.mem_range.2 hsJ)
  push Not at this
  unfold hRun
  rw [if_neg this.1, if_neg this.2, one_mul]

lemma card_runSupport_le (J t : ℕ) (S : Finset ℕ) :
    (runSupport J t S).card ≤ S.card * (t + 1) := by
  classical
  have hsub : runSupport J t S ⊆ S.biUnion (fun q => Ico (q - 1) (q + t)) := by
    intro s hs
    unfold runSupport at hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_biUnion]
    rcases hs.2 with ⟨q, hq, h1, h2⟩ | h
    · exact ⟨q, hq, Finset.mem_Ico.2 ⟨by omega, h2⟩⟩
    · exact ⟨s + 1, h, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ q ∈ S, (Ico (q - 1) (q + t)).card ≤ ∑ _q ∈ S, (t + 1) := by
        apply Finset.sum_le_sum
        intro q _
        rw [Nat.card_Ico]
        omega
    _ = S.card * (t + 1) := by rw [Finset.sum_const, smul_eq_mul]

end ZeroFreePowers
