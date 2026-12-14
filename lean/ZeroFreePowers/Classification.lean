import ZeroFreePowers.Closure

/-!
# Theorem 3.3: the minimal forbidden `(r+1)`-digit words

Let `r = rIndex M`, `T = 10^r` and `u = R_r - M`. For an `r`-digit word `A` and a digit `d`,
put `B = M A mod T` (the start of the output interval of `A`) and
`Q = (10 B + M d) mod 10 T` (the start of the output interval of `10 A + d`).
Then `10 A + d` is minimal forbidden exactly when `B > u` and `u < Q < T`.
-/

namespace ZeroFreePowers

/-- The output of a word `10 A + d` starts at `(10 (M A mod T) + M d) mod 10 T`. -/
lemma output_append (M T A d c : ℕ) :
    (M * (10 * A + d) + c) % (10 * T) =
      ((10 * (M * A % T) + M * d) % (10 * T) + c) % (10 * T) := by
  rw [Nat.mod_add_mod]
  have h2 : 10 * (M * A) = 10 * (M * A % T) + 10 * T * (M * A / T) := by
    have := Nat.mod_add_div (M * A) T
    calc 10 * (M * A) = 10 * (M * A % T + T * (M * A / T)) := by rw [this]
      _ = _ := by ring
  rw [show M * (10 * A + d) + c = 10 * (M * A) + M * d + c by ring, h2,
    show 10 * (M * A % T) + 10 * T * (M * A / T) + M * d + c
      = 10 * (M * A % T) + M * d + c + 10 * T * (M * A / T) by ring,
    Nat.add_mul_mod_self_left]

/-- Theorem 3.3 (second part), restated: an `r`-digit word is allowed iff `u < M y mod T`. -/
lemma allowed_rIndex_iff {M : ℕ} (hM : 1 ≤ M) (y : ℕ) :
    Allowed M (rIndex M) y ↔ repunit (rIndex M) - M < M * y % 10 ^ rIndex M := by
  rw [← not_le, ← forbidden_rIndex_iff hM]
  simp only [Forbidden, not_not]

/-- **Theorem 3.3 (third part).** For `M ≥ 1` and a digit `d`, the `(r+1)`-digit word
`10 A + d` is minimal forbidden if and only if `u < B`, `u < Q` and `Q < T`, where `T = 10^r`,
`u = R_r - M`, `B = M A mod T` and `Q = (10 B + M d) mod 10 T`. -/
theorem minimalForbidden_iff {M : ℕ} (hM : 1 ≤ M) {A d : ℕ} (hd : d < 10) :
    MinimalForbidden M (rIndex M) (10 * A + d) ↔
      repunit (rIndex M) - M < M * A % 10 ^ rIndex M ∧
      repunit (rIndex M) - M < (10 * (M * A % 10 ^ rIndex M) + M * d) % (10 * 10 ^ rIndex M) ∧
      (10 * (M * A % 10 ^ rIndex M) + M * d) % (10 * 10 ^ rIndex M) < 10 ^ rIndex M := by
  have hMR : M ≤ repunit (rIndex M) := le_repunit_rIndex M
  have hRT := repunit_lt (rIndex M)
  have hTpos : 0 < 10 ^ rIndex M := by positivity
  have hR1 : repunit (rIndex M + 1) = 10 ^ rIndex M + repunit (rIndex M) := by
    have := nine_mul_repunit (rIndex M); have := nine_mul_repunit (rIndex M + 1)
    rw [pow_succ] at *; omega
  have h10T : 10 ^ (rIndex M + 1) = 10 * 10 ^ rIndex M := by rw [pow_succ, Nat.mul_comm]
  have hout : ∀ c, (M * (10 * A + d) + c) % 10 ^ (rIndex M + 1) =
      ((10 * (M * A % 10 ^ rIndex M) + M * d) % (10 * 10 ^ rIndex M) + c) %
        (10 * 10 ^ rIndex M) := fun c => by rw [h10T, output_append]
  have hsuf : M * ((10 * A + d) % 10 ^ rIndex M) % 10 ^ rIndex M =
      (10 * (M * A % 10 ^ rIndex M) + M * d) % (10 * 10 ^ rIndex M) % 10 ^ rIndex M := by
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 10 rfl), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    show Nat.ModEq _ _ _
    rw [show M * (10 * A + d) = 10 * (M * A) + M * d by ring]
    exact (((Nat.mod_modEq (M * A) _).symm.mul_left 10).add_right (M * d))
  have hpre : (10 * A + d) / 10 = A := by omega
  have hsplit : ∀ o, o < 10 ^ (rIndex M + 1) →
      (ZeroFreeWord (rIndex M + 1) o ↔
        o / 10 ^ rIndex M ≠ 0 ∧ ZeroFreeWord (rIndex M) (o % 10 ^ rIndex M)) :=
    fun o ho => zeroFreeWord_succ_top ho
  have hmodsuf : ∀ c, (M * ((10 * A + d) % 10 ^ rIndex M) + c) % 10 ^ rIndex M =
      ((10 * (M * A % 10 ^ rIndex M) + M * d) % (10 * 10 ^ rIndex M) + c) % 10 ^ rIndex M := by
    intro c
    rw [← Nat.mod_add_mod, hsuf, Nat.mod_add_mod]
  unfold MinimalForbidden Forbidden
  rw [hpre, allowed_rIndex_iff hM, allowed_rIndex_iff hM, hsuf]
  have hnines := zeroFreeWord_nines (rIndex M + 1)
  rw [h10T] at hnines hsplit
  -- abstract the quantities of the statement
  generalize hr : rIndex M = r at *
  generalize hT : 10 ^ r = T at *
  generalize hB : M * A % T = B at *
  generalize hQ : (10 * B + M * d) % (10 * T) = Q at *
  have hQlt : Q < 10 * T := hQ ▸ Nat.mod_lt _ (by omega)
  constructor
  · rintro ⟨hF, hsufA, hpreA⟩
    have hQT : Q < T := by
      by_contra hQT
      push Not at hQT
      apply hF
      obtain ⟨c, hc, hz⟩ := (allowed_rIndex_iff (M := M) hM ((10 * A + d) % 10 ^ rIndex M)).2
        (by rw [hr, hT, hsuf]; exact hsufA)
      rw [hr, hT, hmodsuf] at hz
      by_cases hwrap : 10 * T ≤ Q + c
      · -- the output interval reaches `10 T - 1 = 99…9`
        refine ⟨10 * T - 1 - Q, by omega, ?_⟩
        rw [hout, show Q + (10 * T - 1 - Q) = 10 * T - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
        exact hnines
      · -- the leading output digit is nonzero and the lower digits are zero-free
        refine ⟨c, hc, ?_⟩
        rw [hout, Nat.mod_eq_of_lt (by omega), hsplit _ (by omega)]
        exact ⟨(Nat.div_pos (show T ≤ Q + c by omega) (show 0 < T by omega)).ne', hz⟩
    exact ⟨hpreA, by rwa [Nat.mod_eq_of_lt hQT] at hsufA, hQT⟩
  · rintro ⟨hBu, hQu, hQT⟩
    refine ⟨?_, by rwa [Nat.mod_eq_of_lt hQT], hBu⟩
    rintro ⟨c, hc, hz⟩
    rw [hout, Nat.mod_eq_of_lt (by omega)] at hz
    exact not_zeroFreeWord_of_lt_repunit (by omega) hz

end ZeroFreePowers
