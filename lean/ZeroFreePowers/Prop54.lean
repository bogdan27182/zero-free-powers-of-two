import ZeroFreePowers.Sparse54

/-!
# Proposition 5.4

The four searches of `SparseCompute` (about `2 · 10^8` nodes) are evaluated by compiled code
through `native_decide`, which adds the axiom `Lean.ofReduceBool` to `prop_5_4`.
-/

namespace ZeroFreePowers

open SparseCompute

theorem sparse_searches_ok :
    (allOkPar cfgWeight5 && allOkPar cfgRuns3 && allOkPar cfgRuns2b25 &&
      allOkPar cfgRuns2b125) = true := by native_decide

/-- **Proposition 5.4.** If `n > 86` and `2^n` is zero-free, then `u = ⌊n/4⌋` has at least six
nonzero base-five digits, at least four runs of constant nonzero digits in base five, and at least
three runs in base 25 and in base 125 (a change between unequal nonzero digits starts a new run).
`statFrom runs p u 0 (u + 1)` counts, over all base-`5^p` digits of `u`, the nonzero digits
(`runs = false`) or the runs (`runs = true`). -/
theorem prop_5_4 {n : ℕ} (hn : 86 < n) (hz : NoZeroDigit (2 ^ n)) :
    6 ≤ statFrom false 1 (n / 4) 0 (n / 4 + 1) ∧ 4 ≤ statFrom true 1 (n / 4) 0 (n / 4 + 1) ∧
      3 ≤ statFrom true 2 (n / 4) 0 (n / 4 + 1) ∧ 3 ≤ statFrom true 3 (n / 4) 0 (n / 4 + 1) := by
  have h := sparse_searches_ok
  simp only [Bool.and_eq_true, allOkPar_eq] at h
  exact prop_5_4_of h.1.1.1 h.1.1.2 h.1.2 h.2 hn hz

end ZeroFreePowers
