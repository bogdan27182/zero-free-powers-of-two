import ZeroFreePowers.Cor53Padic
import Mathlib.Algebra.Polynomial.Identities

/-!
# Corollary 5.3: polynomial values fill a residue class

If `P'(a₀) = 5^v c` with `5 ∤ c`, then `y ↦ (P(a₀ + 5^(v+1) y) - P(a₀)) / 5^(2v+1)` is injective,
hence bijective, modulo every `5^N`, so `P(a₀ + 5^(v+1) y)` meets every class modulo `5^(2v+1+N)`
inside the class of `P(a₀)` modulo `5^(2v+1)` (`hensel_fill`).
-/

namespace ZeroFreePowers

open Polynomial

/-- The Taylor step: `P(a + h) - P(a) = h (P'(a) + h k)`. -/
lemma eval_add_sub (P : ℤ[X]) (a h : ℤ) :
    ∃ k : ℤ, P.eval (a + h) - P.eval a = h * ((derivative P).eval a + h * k) := by
  obtain ⟨k, hk⟩ := P.binomExpansion a h
  exact ⟨k, by rw [hk]; ring⟩

lemma derivative_congr (P : ℤ[X]) (a y : ℤ) (v : ℕ) :
    ∃ k : ℤ, (derivative P).eval (a + 5 ^ (v + 1) * y) = (derivative P).eval a + 5 ^ (v + 1) * k := by
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (a + 5 ^ (v + 1) * y) a (derivative P)
  refine ⟨y * k, ?_⟩
  rw [show a + 5 ^ (v + 1) * y - a = 5 ^ (v + 1) * y by ring] at hk
  linarith [hk]

/-- **Polynomial values fill a class.** -/
theorem hensel_fill (P : ℤ[X]) (a₀ : ℤ) (v : ℕ) (c : ℤ) (hc : ¬ (5 : ℤ) ∣ c)
    (hP' : (derivative P).eval a₀ = 5 ^ v * c) (N : ℕ) (w : ℤ)
    (hw : w ≡ P.eval a₀ [ZMOD 5 ^ (2 * v + 1)]) :
    ∃ y : ℕ, P.eval (a₀ + 5 ^ (v + 1) * y) ≡ w [ZMOD 5 ^ (2 * v + 1 + N)] := by
  -- `P(a₀ + 5^(v+1) y) - P(a₀) = 5^(2v+1) g(y)`
  have hdiv : ∀ y : ℤ, (5 : ℤ) ^ (2 * v + 1) ∣ P.eval (a₀ + 5 ^ (v + 1) * y) - P.eval a₀ := by
    intro y
    obtain ⟨k, hk⟩ := eval_add_sub P a₀ (5 ^ (v + 1) * y)
    rw [hk, hP']
    exact ⟨y * (c + 5 * y * k), by ring⟩
  set g : ℤ → ℤ := fun y => (P.eval (a₀ + 5 ^ (v + 1) * y) - P.eval a₀) / 5 ^ (2 * v + 1)
    with hg
  have hgspec : ∀ y, P.eval (a₀ + 5 ^ (v + 1) * y) = P.eval a₀ + 5 ^ (2 * v + 1) * g y := by
    intro y
    rw [hg]
    simp only
    rw [Int.mul_ediv_cancel' (hdiv y)]
    ring
  -- `g(y) - g(y') = (y - y') u` with `5 ∤ u`
  have hgdiff : ∀ y y' : ℤ, ∃ u : ℤ, ¬ (5 : ℤ) ∣ u ∧ g y - g y' = (y - y') * u := by
    intro y y'
    obtain ⟨k1, hk1⟩ := derivative_congr P a₀ y' v
    obtain ⟨k2, hk2⟩ := eval_add_sub P (a₀ + 5 ^ (v + 1) * y') (5 ^ (v + 1) * (y - y'))
    refine ⟨c + 5 * k1 + 5 * (y - y') * k2, ?_, ?_⟩
    · intro h5
      apply hc
      have : (5 : ℤ) ∣ 5 * k1 + 5 * (y - y') * k2 := ⟨k1 + (y - y') * k2, by ring⟩
      have h := Int.dvd_sub h5 this
      simpa using h
    · have e1 : a₀ + 5 ^ (v + 1) * y' + 5 ^ (v + 1) * (y - y') = a₀ + 5 ^ (v + 1) * y := by ring
      rw [e1, hk1, hP'] at hk2
      have h1 := hgspec y
      have h2 := hgspec y'
      have hkey : (5 : ℤ) ^ (2 * v + 1) * (g y - g y') =
          5 ^ (2 * v + 1) * ((y - y') * (c + 5 * k1 + 5 * (y - y') * k2)) := by
        linear_combination hk2 + h2 - h1
      exact mul_left_cancel₀ (by positivity) hkey
  -- injectivity modulo `5^N`, hence surjectivity
  have h5N : (5 ^ N : ℕ) ≠ 0 := by positivity
  have : NeZero (5 ^ N) := ⟨h5N⟩
  have hirr : Irreducible (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.2 (by norm_num)).irreducible
  set φ : ZMod (5 ^ N) → ZMod (5 ^ N) := fun z => ((g (z.val : ℤ) : ℤ) : ZMod (5 ^ N)) with hφ
  have hinj : Function.Injective φ := by
    intro z z' h
    simp only [hφ] at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨u, hu5, hu⟩ := hgdiff (z'.val : ℤ) (z.val : ℤ)
    rw [hu] at h
    have hcop : IsCoprime (((5 ^ N : ℕ) : ℤ)) u := by
      push_cast
      exact IsCoprime.pow_left ((hirr.coprime_iff_not_dvd).2 hu5)
    have hdvd := hcop.dvd_of_dvd_mul_right h
    have : ((z.val : ℤ) : ZMod (5 ^ N)) = ((z'.val : ℤ) : ZMod (5 ^ N)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 hdvd
    simpa using this
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.1 hinj
  -- the target
  obtain ⟨t, ht⟩ : (5 : ℤ) ^ (2 * v + 1) ∣ w - P.eval a₀ := Int.ModEq.dvd hw.symm
  obtain ⟨z, hz⟩ := hsurj ((t : ℤ) : ZMod (5 ^ N))
  refine ⟨z.val, ?_⟩
  rw [hgspec]
  simp only [hφ] at hz
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  obtain ⟨q, hq⟩ := hz
  push_cast at hq
  refine Int.modEq_iff_dvd.2 ⟨q, ?_⟩
  rw [pow_add]
  linear_combination ht + (5 : ℤ) ^ (2 * v + 1) * hq

end ZeroFreePowers
