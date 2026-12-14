import ZeroFreePowers.Sec6RunMoments

/-!
# Corollary 6.7, part D: the class against the independent model

For `n` in a class `C`, let `V_n` be the number of starts of `t` zeros in the remote window of
`2^n`. `run_count_compare`: `∑_{n ∈ C} C(V_n, k)` is `|C| runE J t k` up to `(J+1)^k B`, where
`B` bounds the total variation sums of Theorem 6.5 for up to `k(t+1)` positions.
`run_bonf`: the Bonferroni bounds for `|{n ∈ C : V_n = 0}|`.
-/

namespace ZeroFreePowers

open Finset

/-- The digits of the remote window of `2^n`. -/
def winDigits (J n : ℕ) : ℕ → ℕ := fun s => digit (2 ^ n) (J + s)

/-- The number of starts of `t` zeros in the remote window. -/
def numStarts (J t n : ℕ) : ℕ := ((range (J + 1 - t)).filter (StartEv t (winDigits J n))).card

/-- **The binomial moments of the number of starts, on one class.** -/
lemma run_count_compare {J t k : ℕ} (C : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h65 : ∀ r : ℕ, r ≤ k * (t + 1) → ∀ p : Fin r → ℕ, Function.Injective p →
      (∀ i, J ≤ p i ∧ p i < 2 * J) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ r| ≤ B) :
    |∑ n ∈ C, ((numStarts J t n).choose k : ℝ) - C.card * runE J t k| ≤ ((J + 1 : ℕ) : ℝ) ^ k * B := by
  classical
  set Q := range (J + 1 - t) with hQ
  have hrow : ∀ n, ((numStarts J t n).choose k : ℝ) =
      ∑ S ∈ Q.powersetCard k, ∏ s ∈ range J, hRun t S s (winDigits J n s) := by
    intro n
    unfold numStarts
    rw [choose_card_filter]
    apply Finset.sum_congr rfl
    intro S hS
    rw [prod_hRun S (starts_bound (Finset.mem_powersetCard.1 hS).1)]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  unfold runE
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : ∀ S ∈ Q.powersetCard k, |∑ n ∈ C, ∏ s ∈ range J, hRun t S s (winDigits J n s) -
      C.card * runInd J t S| ≤ B := by
    intro S hS
    have hSk := (Finset.mem_powersetCard.1 hS).2
    have hP := card_runSupport_le J t S
    rw [hSk] at hP
    exact prod_compare (J := J) C (hRun t S) (runSupport J t S) (Finset.filter_subset _ _)
      (abs_hRun_le t S) (fun s hs x => by
        by_cases hsJ : s < J
        · exact hRun_one S hs hsJ x
        · unfold hRun
          have h1 : ¬ InRun t S s := by
            rintro ⟨q, hq, _, h2⟩
            have := starts_bound (Finset.mem_powersetCard.1 hS).1 q hq
            omega
          have h2 : ¬ (s + 1 ∈ S) := by
            intro h
            have := starts_bound (Finset.mem_powersetCard.1 hS).1 (s + 1) h
            omega
          rw [if_neg h1, if_neg h2, one_mul])
      (h65 _ hP)
  calc ∑ S ∈ Q.powersetCard k, |∑ n ∈ C, ∏ s ∈ range J, hRun t S s (winDigits J n s) -
        C.card * runInd J t S|
      ≤ ∑ _S ∈ Q.powersetCard k, B := Finset.sum_le_sum hS
    _ = ((Q.powersetCard k).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((J + 1 : ℕ) : ℝ) ^ k * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        rw [Finset.card_powersetCard, hQ, Finset.card_range]
        calc (((J + 1 - t).choose k : ℕ) : ℝ) ≤ ((J + 1 - t : ℕ) : ℝ) ^ k / k.factorial :=
              Nat.choose_le_pow_div _ _
          _ ≤ ((J + 1 - t : ℕ) : ℝ) ^ k := div_le_self (by positivity)
              (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
          _ ≤ ((J + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast Nat.sub_le _ _) _

/-- **The Bonferroni bounds on a class.** -/
lemma run_bonf {J t : ℕ} (C : Finset ℕ) (M : ℕ) :
    ∑ k ∈ range (2 * M + 2), (-1 : ℝ) ^ k * ∑ n ∈ C, ((numStarts J t n).choose k : ℝ) ≤
      ((C.filter (fun n => numStarts J t n = 0)).card : ℝ) ∧
    ((C.filter (fun n => numStarts J t n = 0)).card : ℝ) ≤
      ∑ k ∈ range (2 * M + 1), (-1 : ℝ) ^ k * ∑ n ∈ C, ((numStarts J t n).choose k : ℝ) := by
  rw [Finset.natCast_card_filter]
  simp_rw [Finset.mul_sum]
  constructor
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun n _ => bonf_lower _ M
  · rw [Finset.sum_comm (s := range (2 * M + 1))]
    exact Finset.sum_le_sum fun n _ => bonf_upper _ M

lemma noRun_iff_numStarts {J t n : ℕ} :
    ¬ HasZeroRun J t (winDigits J n) ↔ numStarts J t n = 0 := by
  rw [hasZeroRun_iff, numStarts, Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]

end ZeroFreePowers
