import ZeroFreePowers.Lem64Pre

/-!
# Lemma 6.4, part G: the window of degrees

`W = [⌈γ/(k+s)⌉, ⌊γ/(k+s/2)⌋]`. For `t ∈ W` the reduced denominator `q_t = 5^(γ - k t + v₅(t!))`
lies between `P^(t/2)` and `P^(3t/2)` (`P = 5^s`), and the term `j = t` dominates the valuation of
`b_t` once `k ≥ D/4 + 1`. The window has at least `γ s / (2(k+s)²) - 1` elements, all at least
`γ/(k+s)`.
-/

namespace ZeroFreePowers

open Finset

/-- The window of degrees. -/
noncomputable def window (k s γ : ℕ) : Finset ℕ :=
  Icc ⌈(γ : ℝ) / (k + s)⌉₊ ⌊(γ : ℝ) / (k + s / 2)⌋₊

lemma window_props {k s γ D : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hD : D = γ / k)
    (hdom : (D : ℝ) / 4 + 1 ≤ k) (hγ : 1 ≤ γ) :
    window k s γ ⊆ Icc 1 D ∧
    (∀ t ∈ window k s γ, k * t - e5 t < γ ∧ s * t ≤ 2 * (γ - (k * t - e5 t)) ∧
      2 * (γ - (k * t - e5 t)) ≤ 3 * (s * t) ∧
      ∀ j, t < j → j < D + 1 → k * t - e5 t + 1 ≤ k * j - e5 j) ∧
    (∀ t ∈ window k s γ, (γ : ℝ) / (k + s) ≤ t) ∧
    (γ : ℝ) * (s / 2) / ((k + s / 2) * (k + s)) - 1 ≤ (window k s γ).card := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hγr : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hks : (0 : ℝ) < k + s := by linarith
  have hks2 : (0 : ℝ) < k + s / 2 := by linarith
  -- bounds for a member of the window
  have hmem : ∀ t ∈ window k s γ, (γ : ℝ) / (k + s) ≤ t ∧ (t : ℝ) ≤ (γ : ℝ) / (k + s / 2) := by
    intro t ht
    unfold window at ht
    rw [Finset.mem_Icc] at ht
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast ht.1),
      (by exact_mod_cast ht.2 : (t : ℝ) ≤ ⌊(γ : ℝ) / (k + s / 2)⌋₊).trans (Nat.floor_le (by positivity))⟩
  have hnat : ∀ t ∈ window k s γ, γ ≤ t * k + t * s ∧ 2 * (t * k) + t * s ≤ 2 * γ ∧ 1 ≤ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (div_pos (by linarith) hks) h1
    rw [div_le_iff₀ hks] at h1
    rw [le_div_iff₀ hks2] at h2
    refine ⟨?_, ?_, ?_⟩
    · have : (γ : ℝ) ≤ t * k + t * s := by linarith
      exact_mod_cast this
    · have : 2 * ((t : ℝ) * k) + t * s ≤ 2 * γ := by linarith
      exact_mod_cast this
    · exact_mod_cast (show (1 : ℝ) ≤ t from by
        have : (0 : ℕ) < t := by exact_mod_cast ht0
        exact_mod_cast this)
  have hDk : D + 4 ≤ 4 * k := by
    have : (D : ℝ) + 4 ≤ 4 * k := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_, fun t ht => (hmem t ht).1, ?_⟩
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hnat t ht
    rw [Finset.mem_Icc]
    refine ⟨h3, ?_⟩
    rw [hD, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hnat t ht
    have he := four_e5_le t
    have hst : t ≤ s * t := Nat.le_mul_of_pos_left t (by omega)
    have hts : t * s = s * t := Nat.mul_comm t s
    have hkt : t * k = k * t := Nat.mul_comm t k
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj hjD
    have hej := four_e5_le j
    have hkj : k * (t + 1) ≤ k * j := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_succ] at hkj
    omega
  · unfold window
    rw [Nat.card_Icc]
    have h1 : (γ : ℝ) / (k + s / 2) - 1 < ⌊(γ : ℝ) / (k + s / 2)⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (⌈(γ : ℝ) / (k + s)⌉₊ : ℝ) < (γ : ℝ) / (k + s) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (γ : ℝ) * (s / 2) / ((k + s / 2) * (k + s)) = (γ : ℝ) / (k + s / 2) - (γ : ℝ) / (k + s) := by
      field_simp
      ring
    have h4 : ((⌊(γ : ℝ) / (k + s / 2)⌋₊ : ℝ) + 1 - ⌈(γ : ℝ) / (k + s)⌉₊) ≤
        ((⌊(γ : ℝ) / (k + s / 2)⌋₊ + 1 - ⌈(γ : ℝ) / (k + s)⌉₊ : ℕ) : ℝ) := by
      rcases le_or_gt ⌈(γ : ℝ) / (k + s)⌉₊ (⌊(γ : ℝ) / (k + s / 2)⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]; push_cast; rfl
      · rw [Nat.sub_eq_zero_of_le h.le]
        have : ((⌊(γ : ℝ) / (k + s / 2)⌋₊ : ℝ) + 1) < ⌈(γ : ℝ) / (k + s)⌉₊ := by exact_mod_cast h
        push_cast
        linarith
    rw [h3]
    linarith

end ZeroFreePowers
