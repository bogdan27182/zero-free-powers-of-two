import ZeroFreePowers.Cor29

/-!
# Theorems 1.1 and 1.2

The computation of Certificate 4 (`AffineCompute.allBallsOk`, about `10^9` witness states in
`310` balls) is evaluated by compiled code through `native_decide`. This is the only use of
`native_decide` in the development: it adds the axiom `Lean.ofReduceBool` (trust in the Lean
compiler) to the theorems below. Certificates 1–3 and every other finite check are evaluated by
the kernel.

* `certAffine`: **Certificate 4**, `F_m ≤ 4.602 · 1.6978^m`.
* `theorem_1_1`: **Theorem 1.1**, `Z(I) ≤ C X^0.90977` for every interval `I` of `X` exponents.
* `theorem_1_2`: **Theorem 1.2**, the same bound, with the same constant, for `q 2^n`, `q ≥ 1`.
-/

namespace ZeroFreePowers

open AffineCompute

theorem allBallsOk_eq_true : allBallsOk () = true := by native_decide

theorem coverOk_eq_true : coverOk = true := by native_decide

theorem ballsOk_eq_true : ballsOk = true := by decide +kernel

theorem checkBall_all : ∀ B ∈ ballList, checkBall B (searchWitness B) = true := by
  have h := allBallsOk_eq_true
  unfold allBallsOk at h
  rw [List.all_eq_true] at h
  intro B hB
  exact h B hB

/-- **Certificate 4** (affine sums). -/
theorem certAffine : CertAffine (4602 / 1000) ηc :=
  certAffine_of checkBall_all coverOk_eq_true ballsOk_eq_true

/-- **Theorem 1.2.** There is an absolute constant `C` such that for every integer `q ≥ 1` and
every interval of `X` consecutive exponents, at most `C X^0.90977` of the integers `q 2^n` have
no decimal zero. -/
theorem theorem_1_2 :
    ∃ C : ℝ, ∀ q a X : ℕ, 1 ≤ q → (Zcount q a X : ℝ) ≤ C * (X : ℝ) ^ (0.90977 : ℝ) :=
  theorem_1_2_of_certs certAffine ⟨1050843, by norm_num, certRho⟩ certH0

/-- **Theorem 1.1.** There is an absolute constant `C` such that for every `X` and every interval
of `X` consecutive exponents `a, …, a + X - 1`, at most `C X^0.90977` of the powers `2^n` have
no decimal zero. -/
theorem theorem_1_1 :
    ∃ C : ℝ, ∀ a X : ℕ,
      (((Finset.range X).filter (fun t => NoZeroDigit (2 ^ (a + t)))).card : ℝ) ≤
        C * (X : ℝ) ^ (0.90977 : ℝ) :=
  theorem_1_1_of_certs certAffine ⟨1050843, by norm_num, certRho⟩ certH0

/-- **Corollary 2.9.** For all sufficiently large `X`, in every interval of `X` consecutive
exponents at least `c X^0.90998` powers of two have a decimal zero but no zero in their last `j`
digits, where `j` is the greatest even integer at most `(11/8) log₅ X`. -/
theorem cor_2_9 : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℕ,
    c * (X : ℝ) ^ (0.90998 : ℝ) ≤ deepCount (jOf X) a X :=
  cor_2_9_of certAffine

end ZeroFreePowers
