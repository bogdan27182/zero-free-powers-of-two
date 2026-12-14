import ZeroFreePowers.Prop210
import ZeroFreePowers.Theorem11

/-!
# Proposition 2.10

There is an absolute `c > 0` such that, for `a ≥ 0` and `5 ∤ d`, at most `O(X^0.91032)` of the
exponents `a + d t`, `0 ≤ t < X`, give powers `2^(a+dt)` with at most `c log X` decimal zeros; the
constant is uniform in `a` and `d`. This is `prop_2_10_of` with Certificate 4 (`certAffine`).
-/

namespace ZeroFreePowers

/-- **Proposition 2.10.** -/
theorem prop_2_10 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ a d X : ℕ, ¬ 5 ∣ d →
      ((((Finset.range X).filter
          (fun t => (zeroCount (2 ^ (a + d * t)) : ℝ) ≤ c * Real.log X)).card : ℝ)) ≤
        C * (X : ℝ) ^ (0.91032 : ℝ) :=
  prop_2_10_of certAffine

end ZeroFreePowers
