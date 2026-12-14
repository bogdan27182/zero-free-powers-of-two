import ZeroFreePowers.Words

/-!
# Lemma 3.9: zero-free words cover all residues modulo a slightly larger power of two

`Covers t h`: the zero-free `t`-digit words represent every residue modulo `2^(t+h)`.

**Lemma 3.9.** For each `h` there is `b(h)` with `Covers t h` for every `t ≥ b(h)`.

* `Covers.succ`: prepending a units digit of the right parity preserves coverage.
* `exists_pair`: for `Δ ≤ 5 R_ℓ` and any target, there is a zero-free `ℓ`-digit `V` with
  `V + Δ` also zero-free and `V` in a prescribed class modulo `2^ℓ` (the paper's balanced
  digits of `Δ`, chosen one digit at a time).
* `Covers.step`: with `ℓ = b + h + 1` and `Δ = 2^(ℓ+b+h)`, the two words `V + 10^ℓ A` and
  `V + Δ + 10^ℓ A` differ by `2^(ℓ+b+h)`, so one of them has the right next bit.
-/

namespace ZeroFreePowers

/-- A zero-free `ℓ`-digit word below a zero-free `b`-digit word. -/
lemma ZeroFreeWord.concat {ℓ b W A : ℕ} (hW : ZeroFreeWord ℓ W) (hA : ZeroFreeWord b A) :
    ZeroFreeWord (ℓ + b) (W + 10 ^ ℓ * A) := by
  have hpos : 0 < 10 ^ ℓ := by positivity
  have hmod : (W + 10 ^ ℓ * A) % 10 ^ ℓ = W := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW.lt]
  have hdiv : (W + 10 ^ ℓ * A) / 10 ^ ℓ = A := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hW.lt, zero_add]
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := hW.lt
    have h2 : 10 ^ ℓ * (A + 1) ≤ 10 ^ ℓ * 10 ^ b := Nat.mul_le_mul_left _ hA.lt
    rw [pow_add]
    nlinarith
  · rcases Nat.lt_or_ge i ℓ with h | h
    · rw [← digit_mod_pow h, hmod]; exact hW.2 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = ℓ + j := ⟨i - ℓ, by omega⟩
      rw [← digit_div_pow, hdiv]; exact hA.2 j (by omega)

/-- `Covers t h`: the zero-free `t`-digit words represent every residue modulo `2^(t+h)`. -/
def Covers (t h : ℕ) : Prop := ∀ T, ∃ x, ZeroFreeWord t x ∧ x ≡ T [MOD 2 ^ (t + h)]

/-- An inverse of `e` modulo `M ≥ 1`, for `e` coprime to `M`. -/
lemma exists_mul_modEq_one {e M : ℕ} (hM : 1 ≤ M) (h : Nat.Coprime e M) :
    ∃ x, e * x ≡ 1 [MOD M] := by
  rcases Nat.lt_or_ge 1 M with h1 | h1
  · obtain ⟨x, -, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime h h1
    exact ⟨x, by unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt h1]⟩
  · have : M = 1 := by omega
    subst this
    exact ⟨0, Nat.modEq_one⟩

/-- Appending the units digit `d`: if `y ≡ 5⁻¹ (T + 10 M - d) / 2 (mod M)` and `d ≡ T (mod 2)`,
then `10 y + d ≡ T (mod 2 M)`. -/
lemma ten_mul_add_modEq {M y d T i5 : ℕ} (hi5 : 5 * i5 ≡ 1 [MOD M]) (hd : d ≤ 10)
    (hpar : d % 2 = T % 2) (hM : 1 ≤ M) (hy : y ≡ i5 * ((T + 10 * M - d) / 2) [MOD M]) :
    10 * y + d ≡ T [MOD 2 * M] := by
  set E := (T + 10 * M - d) / 2 with hE
  have h2E : 2 * E = T + 10 * M - d := by omega
  have h5y : 5 * y ≡ E [MOD M] := by
    calc 5 * y ≡ 5 * (i5 * E) [MOD M] := hy.mul_left 5
      _ = (5 * i5) * E := by ring
      _ ≡ 1 * E [MOD M] := hi5.mul_right E
      _ = E := one_mul E
  have h10 : 2 * (5 * y) ≡ 2 * E [MOD 2 * M] := h5y.mul_left' 2
  have hstep : 10 * y + d ≡ T + 10 * M [MOD 2 * M] := by
    rw [show 10 * y + d = 2 * (5 * y) + d by ring, show T + 10 * M = 2 * E + d by omega]
    exact h10.add_right d
  refine hstep.trans ?_
  unfold Nat.ModEq
  rw [show T + 10 * M = T + 2 * M * 5 by ring, Nat.add_mul_mod_self_left]

lemma two_pow_succ_eq (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]

/-- Prepending a units digit preserves coverage. -/
lemma Covers.succ {t h : ℕ} (hc : Covers t h) : Covers (t + 1) h := by
  intro T
  set M := 2 ^ (t + h) with hM
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  obtain ⟨i5, hi5⟩ := exists_mul_modEq_one (e := 5) hM1 (Nat.Coprime.pow_right _ (by norm_num))
  set d := if T % 2 = 0 then 2 else 1 with hd
  have hd12 : 1 ≤ d ∧ d ≤ 2 := by rw [hd]; split_ifs <;> omega
  have hdT : d % 2 = T % 2 := by rw [hd]; split_ifs <;> omega
  obtain ⟨y, hy, hyE⟩ := hc (i5 * ((T + 10 * M - d) / 2))
  refine ⟨10 * y + d, ?_, ?_⟩
  · rw [zeroFreeWord_succ]
    refine ⟨by omega, ?_⟩
    rw [show (10 * y + d) / 10 = y by omega]
    exact hy
  · rw [show t + 1 + h = (t + h) + 1 by ring, two_pow_succ_eq, ← hM]
    exact ten_mul_add_modEq hi5 (by omega) hdT hM1 hyE

lemma Covers.mono {t h : ℕ} (hc : Covers t h) {t' : ℕ} (ht : t ≤ t') : Covers t' h := by
  induction t', ht using Nat.le_induction with
  | base => exact hc
  | succ t' _ ih => exact ih.succ

lemma covers_one_zero : Covers 1 0 := by
  intro T
  refine ⟨if T % 2 = 0 then 2 else 1, ?_, ?_⟩
  · split_ifs <;> decide
  · unfold Nat.ModEq
    split_ifs <;> omega

/-! ### Pairs `V`, `V + Δ` of zero-free words -/

/-- For `Δ ≤ 5 R_ℓ` and any `T`, there is a zero-free `ℓ`-digit word `V` with `V + Δ` also a
zero-free `ℓ`-digit word and `V ≡ T (mod 2^ℓ)`. -/
lemma exists_pair (ℓ : ℕ) : ∀ Δ, Δ ≤ 5 * repunit ℓ → ∀ T,
    ∃ V, ZeroFreeWord ℓ V ∧ ZeroFreeWord ℓ (V + Δ) ∧ V ≡ T [MOD 2 ^ ℓ] := by
  induction ℓ with
  | zero =>
    intro Δ hΔ T
    have : Δ = 0 := by simpa [repunit] using hΔ
    subst this
    exact ⟨0, by simp [zeroFreeWord_zero_iff], by simp [zeroFreeWord_zero_iff],
      by simp [Nat.modEq_one]⟩
  | succ ℓ ih =>
    intro Δ hΔ T
    rw [repunit_succ] at hΔ
    set M := 2 ^ ℓ with hM
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    obtain ⟨i5, hi5⟩ := exists_mul_modEq_one (e := 5) hM1 (Nat.Coprime.pow_right _ (by norm_num))
    set r := Δ % 10 with hr
    set q := Δ / 10 with hq
    have hΔqr : Δ = 10 * q + r := by omega
    have hr10 : r < 10 := Nat.mod_lt _ (by norm_num)
    by_cases hr5 : r ≤ 5
    · -- the units digit of `Δ` is at most 5: units digits `d0 ∈ {1, 2}` and `d0 + r ≤ 7`
      set d0 := if T % 2 = 0 then 2 else 1 with hd0
      have hd12 : 1 ≤ d0 ∧ d0 ≤ 2 := by rw [hd0]; split_ifs <;> omega
      have hpar : d0 % 2 = T % 2 := by rw [hd0]; split_ifs <;> omega
      obtain ⟨V', hV', hV'Δ, hmod⟩ := ih q (by omega) (i5 * ((T + 10 * M - d0) / 2))
      refine ⟨10 * V' + d0, ?_, ?_, ?_⟩
      · rw [zeroFreeWord_succ]
        refine ⟨by omega, ?_⟩
        rw [show (10 * V' + d0) / 10 = V' by omega]
        exact hV'
      · rw [zeroFreeWord_succ]
        refine ⟨by omega, ?_⟩
        rw [show (10 * V' + d0 + Δ) / 10 = V' + q by omega]
        exact hV'Δ
      · rw [two_pow_succ_eq, ← hM]
        exact ten_mul_add_modEq hi5 (by omega) hpar hM1 hmod
    · -- the units digit `r ≥ 6`: units digits `d0 ∈ {8, 9}`, a carry, and `Δ' = q + 1`
      set d0 := if T % 2 = 0 then 8 else 9 with hd0
      have hd89 : 8 ≤ d0 ∧ d0 ≤ 9 := by rw [hd0]; split_ifs <;> omega
      have hpar : d0 % 2 = T % 2 := by rw [hd0]; split_ifs <;> omega
      obtain ⟨V', hV', hV'Δ, hmod⟩ := ih (q + 1) (by omega) (i5 * ((T + 10 * M - d0) / 2))
      refine ⟨10 * V' + d0, ?_, ?_, ?_⟩
      · rw [zeroFreeWord_succ]
        refine ⟨by omega, ?_⟩
        rw [show (10 * V' + d0) / 10 = V' by omega]
        exact hV'
      · rw [zeroFreeWord_succ]
        refine ⟨by omega, ?_⟩
        rw [show (10 * V' + d0 + Δ) / 10 = V' + (q + 1) by omega]
        exact hV'Δ
      · rw [two_pow_succ_eq, ← hM]
        exact ten_mul_add_modEq hi5 (by omega) hpar hM1 hmod

/-! ### The induction step on `h` -/

/-- One more binary digit: `x ≡ T (mod D)` implies `x ≡ T` or `x + D ≡ T (mod 2 D)`. -/
lemma modEq_or_add {x T D : ℕ} (hD : 0 < D) (h : x ≡ T [MOD D]) :
    x ≡ T [MOD 2 * D] ∨ x + D ≡ T [MOD 2 * D] := by
  unfold Nat.ModEq at *
  rw [Nat.mul_comm 2 D, Nat.mod_mul, Nat.mod_mul, Nat.mod_mul, Nat.add_mod_right,
    Nat.add_div_right _ hD]
  rcases Nat.mod_two_eq_zero_or_one (x / D) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (T / D) with h2 | h2
  · left; rw [h1, h2, h]
  · right
    rw [show (x / D + 1) % 2 = 1 by omega, h2, h]
  · right
    rw [show (x / D + 1) % 2 = 0 by omega, h2, h]
  · left; rw [h1, h2, h]

/-- **The step of Lemma 3.9.** If `Covers b h`, then `Covers (ℓ + b) (h + 1)` with
`ℓ = b + h + 1`. -/
lemma Covers.step {b h : ℕ} (hc : Covers b h) : Covers (b + h + 1 + b) (h + 1) := by
  intro T
  set ℓ := b + h + 1 with hℓ
  set D := 2 ^ (ℓ + b + h) with hD
  have hDpos : 0 < D := by positivity
  -- `D ≤ 5 R_ℓ`
  have hΔ : D ≤ 5 * repunit ℓ := by
    have h9 := nine_mul_repunit ℓ
    have hk : D = 2 * 4 ^ (b + h) := by
      rw [hD, show ℓ + b + h = 2 * (b + h) + 1 by omega, pow_succ, pow_mul]
      norm_num
      ring
    have h4 : 4 ^ (b + h) ≤ 10 ^ (b + h) := Nat.pow_le_pow_left (by norm_num) _
    have h10 : 10 ^ ℓ = 10 * 10 ^ (b + h) := by rw [hℓ, pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 10 ^ (b + h) := Nat.one_le_pow _ _ (by norm_num)
    omega
  obtain ⟨V, hV, hVD, hVT⟩ := exists_pair ℓ D hΔ T
  -- choose `A` with `V + 10^ℓ A ≡ T (mod D)`
  set K := 2 ^ (ℓ + b + h + 1) * V with hK
  have hKV : V ≤ K := Nat.le_mul_of_pos_left V (by positivity)
  have hKmod : T + K ≡ T [MOD 2 ^ ℓ] := by
    unfold Nat.ModEq
    rw [hK, show 2 ^ (ℓ + b + h + 1) * V = 2 ^ ℓ * (2 ^ (b + h + 1) * V) by
      rw [← mul_assoc, ← pow_add]; congr 2; omega, Nat.add_mul_mod_self_left]
  obtain ⟨Q, hQ⟩ : 2 ^ ℓ ∣ T + K - V :=
    (Nat.modEq_iff_dvd' (by omega)).1 (hKmod.trans hVT.symm).symm
  obtain ⟨i5, hi5⟩ := exists_mul_modEq_one (e := 5 ^ ℓ) (M := 2 ^ (b + h)) Nat.one_le_two_pow
    (Nat.Coprime.pow _ _ (by norm_num))
  obtain ⟨A, hA, hAQ⟩ := hc (i5 * Q)
  have h5A : 5 ^ ℓ * A ≡ Q [MOD 2 ^ (b + h)] := by
    calc 5 ^ ℓ * A ≡ 5 ^ ℓ * (i5 * Q) [MOD 2 ^ (b + h)] := hAQ.mul_left _
      _ = (5 ^ ℓ * i5) * Q := by ring
      _ ≡ 1 * Q [MOD 2 ^ (b + h)] := hi5.mul_right Q
      _ = Q := one_mul Q
  have h10A : 10 ^ ℓ * A ≡ T + K - V [MOD 2 ^ (ℓ + b + h)] := by
    have := h5A.mul_left' (2 ^ ℓ)
    rwa [← mul_assoc, two_pow_mul_five_pow, ← pow_add, ← hQ,
      show ℓ + (b + h) = ℓ + b + h by ring] at this
  have hx : V + 10 ^ ℓ * A ≡ T [MOD D] := by
    have h1 := h10A.add_left V
    rw [show V + (T + K - V) = T + K by omega] at h1
    refine h1.trans ?_
    unfold Nat.ModEq
    rw [hK, show 2 ^ (ℓ + b + h + 1) * V = D * (2 * V) by rw [hD, pow_succ]; ring,
      Nat.add_mul_mod_self_left]
  have hmod : 2 ^ (ℓ + b + (h + 1)) = 2 * D := by
    rw [hD, show ℓ + b + (h + 1) = ℓ + b + h + 1 by ring, two_pow_succ_eq]
  rcases modEq_or_add hDpos hx with h1 | h2
  · exact ⟨V + 10 ^ ℓ * A, hV.concat hA, by rw [hmod]; exact h1⟩
  · refine ⟨(V + D) + 10 ^ ℓ * A, hVD.concat hA, ?_⟩
    rw [hmod, show V + D + 10 ^ ℓ * A = V + 10 ^ ℓ * A + D by ring]
    exact h2

/-- **Lemma 3.9.** For each `h` there is `b(h)` such that for every `t ≥ b(h)` the zero-free
words of length `t` represent every residue modulo `2^(t+h)`. -/
theorem exists_covers (h : ℕ) : ∃ b, ∀ t, b ≤ t → Covers t h := by
  induction h with
  | zero => exact ⟨1, fun t ht => covers_one_zero.mono ht⟩
  | succ h ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b + h + 1 + b, fun t ht => (Covers.step (hb b le_rfl)).mono ht⟩

end ZeroFreePowers
