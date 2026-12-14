import ZeroFreePowers.RealSetsH
import ZeroFreePowers.RealSetsLower

/-!
# Theorem 7.1

`dim_H F = log₁₀ 9` and `dim_H G = log₁₀ b` (also along any progression) are in `RealSetsLower`.
The six-digit certificate for `H` (`10^6` carries) is evaluated by compiled code through `native_decide`,
which adds the axiom `Lean.ofReduceBool` to `dimH_setH_le`.
-/

namespace ZeroFreePowers

open HCompute

theorem hCheck_eq_true : hCheck () = true := by native_decide

/-- **Theorem 7.1, `H`:** `dim_H H ≤ log₁₀(237870/29349) = 0.908746…`. -/
theorem dimH_setH_le : dimH setH ≤ ENNReal.ofReal (Real.logb 10 RH) :=
  dimH_setH_le_of hCheck_eq_true

/-- **Theorem 7.1.** -/
theorem theorem_7_1 :
    dimH setF = ENNReal.ofReal (Real.logb 10 9) ∧
      dimH setG = ENNReal.ofReal (Real.logb 10 ((9 + Real.sqrt 65) / 2)) ∧
      dimH setH ≤ ENNReal.ofReal (Real.logb 10 (237870 / 29349)) ∧
      (∀ a q : ℕ, 1 ≤ q → dimH (setFap a q) = ENNReal.ofReal (Real.logb 10 9) ∧
        dimH (setGap a q) = ENNReal.ofReal (Real.logb 10 ((9 + Real.sqrt 65) / 2))) :=
  ⟨dimH_setF, dimH_setG, dimH_setH_le, fun a q hq => ⟨dimH_setFap a q hq, dimH_setGap a q hq⟩⟩

end ZeroFreePowers
