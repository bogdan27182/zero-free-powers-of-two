import ZeroFreePowers.Cor52
import ZeroFreePowers.Cor53Hensel

/-!
# Corollary 5.3 (conditional on Baker–Wüstholz)

`assembly` abstracts the proof of Corollary 5.2 over the exponent function. Corollary 5.3 applies
it to `F(a) = P(a)`: the 5-adic good point (`exists_good_point`) supplies zero-free endings of all
widths, and `hensel_fill` shows that values of `P` near it reach every residue in the class.
-/

namespace ZeroFreePowers

open Filter Topology Polynomial

set_option maxHeartbeats 8000000 in
/-- **The assembly** behind Corollaries 5.2 and 5.3: an exponent function `F` of polynomial type
(degree `D`, leading coefficient `L`), at least half its argument eventually, compatible with
congruences modulo powers of five, whose values reach every prescribed ending (`horacle`). -/
theorem assembly (hB : BakerBound) {D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) (F : ℕ → ℤ) {r : ℕ}
    (hr : r < 4)
    (hpoly : ∀ a₀ Q m : ℕ, 1 ≤ Q → PolyLead D (4 * L * m * Real.logb 10 2 * (Q : ℝ) ^ D)
      (fun t => m * (Real.logb 10 2 * (4 * (F (a₀ + Q * t) : ℝ) + r))))
    (a₁ : ℕ) (hgrow : ∀ a, a₁ ≤ a → (a : ℤ) ≤ 2 * F a)
    (hcong : ∀ a a' n : ℕ, a ≡ a' [MOD 5 ^ n] → F a ≡ F a' [ZMOD 5 ^ n])
    (k₀ : ℕ) (horacle : ∀ k, k₀ ≤ k → ∀ V, V < 10 ^ k → ∃ u₀ : ℕ, 3 * k + 2 ≤ 4 * u₀ + r ∧
      (∀ i < k + 1, digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) i ≠ 0) ∧
      digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) (k + 1) = 0 ∧
      2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2) / 10 ^ (2 * k + 2) % 10 ^ k = V ∧
      ∃ b : ℕ, F b ≡ ((u₀ % 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k : ℕ) : ℤ)
        [ZMOD 5 ^ (4 * k + 1)]) :
    ∃ c : ℝ, 0 < c ∧ ∃ A₀ : ℝ, ∀ A : ℕ, A₀ ≤ A →
      ∀ U V : ℕ, 10 ^ (⌊c * Real.log A⌋₊ - 1) ≤ U → U < 10 ^ ⌊c * Real.log A⌋₊ →
        V < 10 ^ ⌊c * Real.log A⌋₊ →
        ∃ a : ℕ, A ≤ a ∧ a ≤ 2 * A ∧ 0 ≤ F a ∧
          BeginsWith U (2 ^ (4 * (F a).toNat + r)) ∧
          (∀ i < ⌊c * Real.log A⌋₊ + 1, digit (2 ^ (4 * (F a).toNat + r)) i ≠ 0) ∧
          digit (2 ^ (4 * (F a).toNat + r)) (⌊c * Real.log A⌋₊ + 1) = 0 ∧
          2 ^ (4 * (F a).toNat + r) / 10 ^ (2 * ⌊c * Real.log A⌋₊ + 2) %
            10 ^ ⌊c * Real.log A⌋₊ = V ∧
          KOnesBase5 (F a).toNat ⌊c * Real.log A⌋₊ := by
  obtain ⟨σ, δ, hσ, hδ, T₀, hmant⟩ := exists_mantissa_gen hB hD L hL
  set c : ℝ := min (min σ δ) (1 / 4) / 400 with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcσ : c ≤ σ / 400 := by
    rw [hcdef]; gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δ / 400 := by
    rw [hcdef]; gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 / 1600 := by
    rw [hcdef, div_le_iff₀ (by norm_num)]
    have := min_le_right (min σ δ) (1 / 4)
    linarith
  -- large `A`
  have e1 : ∀ᶠ A : ℝ in atTop, (k₀ + 40 : ℝ) ≤ c * Real.log A :=
    (Real.tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop _
  have e2 : ∀ᶠ A : ℝ in atTop, (20 : ℝ) ≤ A ^ (49 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 20
  have e3 : ∀ᶠ A : ℝ in atTop, T₀ ≤ A ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop T₀
  have e4 : ∀ᶠ A : ℝ in atTop, (5 : ℝ) ≤ A ^ (σ / 2 - 16 * c) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 5
  have e5 : ∀ᶠ A : ℝ in atTop, (9 : ℝ) ≤ A ^ (δ / 2 - 9 * c) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 9
  have e6 : ∀ᶠ A : ℝ in atTop, (a₁ + 4 : ℝ) ≤ A := eventually_ge_atTop _
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  refine ⟨c, hc, A₀, fun A hA U V hU1 hU2 hV => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA₀ A hA
  set k := ⌊c * Real.log A⌋₊ with hkdef
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hApos : (0 : ℝ) < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hk38 : k₀ + 40 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkle : (k : ℝ) ≤ c * Real.log A := Nat.floor_le (by positivity)
  have hlog10 : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10); linarith
  have hlog5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have h10k : (10 : ℝ) ^ k ≤ (A : ℝ) ^ (9 * c) :=
    pow_le_rpow_of_le_log (by norm_num) hA1 hkle hlog10 hc.le
  have h5k : (5 : ℝ) ^ k ≤ (A : ℝ) ^ (4 * c) :=
    pow_le_rpow_of_le_log (by norm_num) hA1 hkle hlog5 hc.le
  have hklog : (k : ℝ) ≤ A / 1600 := by
    have := Real.log_le_sub_one_of_pos hApos
    calc (k : ℝ) ≤ c * Real.log A := hkle
      _ ≤ (1 / 1600) * A := by nlinarith
      _ = A / 1600 := by ring
  -- the ending and the target residue
  obtain ⟨u₀, hu₀big, hdig, hdig0, hVdig, b, hb⟩ := horacle k (by omega) V hV
  set tgt := u₀ % 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k with htgt
  have htgt_u0 : tgt ≡ u₀ [MOD 5 ^ (3 * k + 1)] := by
    unfold Nat.ModEq
    rw [htgt, Nat.add_mul_mod_self_left, Nat.mod_mod]
  set Q := 5 ^ (4 * k + 1) with hQdef
  have hQpos : 0 < Q := by positivity
  have hQ : (Q : ℝ) ≤ 5 * (A : ℝ) ^ (16 * c) := by
    rw [hQdef]
    push_cast
    rw [show 4 * k + 1 = k * 4 + 1 by ring, pow_succ, pow_mul]
    have h5k4 : ((5 : ℝ) ^ k) ^ 4 ≤ ((A : ℝ) ^ (4 * c)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h5k 4
    rw [← Real.rpow_natCast ((A : ℝ) ^ (4 * c)), ← Real.rpow_mul hApos.le] at h5k4
    rw [show (4 * c * ((4 : ℕ) : ℝ)) = 16 * c by push_cast; ring] at h5k4
    linarith
  have hA16 : (A : ℝ) ^ (16 * c) ≤ (A : ℝ) ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  -- `T = ⌊A/Q⌋ - 2 ≥ √A`
  set T := A / Q - 2 with hTdef
  have hdivlow : (A : ℝ) / Q - 1 < ((A / Q : ℕ) : ℝ) := by
    have h1' := Nat.div_add_mod A Q
    have h2' := Nat.mod_lt A hQpos
    have : (A : ℝ) = Q * ((A / Q : ℕ) : ℝ) + ((A % Q : ℕ) : ℝ) := by exact_mod_cast h1'.symm
    have h3' : ((A % Q : ℕ) : ℝ) < Q := by exact_mod_cast h2'
    rw [div_sub_one (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  have hsqrt1 : (1 : ℝ) ≤ (A : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hA1 (by norm_num)
  have hAQ : (A : ℝ) ^ (1 / 2 : ℝ) + 3 ≤ (A : ℝ) / Q := by
    have hQ' : (Q : ℝ) ≤ 5 * (A : ℝ) ^ (1 / 100 : ℝ) := hQ.trans (by linarith)
    have hsplit : (A : ℝ) ^ (49 / 100 : ℝ) * ((A : ℝ) ^ (1 / 100 : ℝ) * (A : ℝ) ^ (1 / 2 : ℝ)) =
        A := by
      rw [← Real.rpow_add hApos, ← Real.rpow_add hApos]; norm_num
    have ha1 := Real.rpow_nonneg hApos.le (1 / 100 : ℝ)
    rw [le_div_iff₀ (by positivity)]
    calc ((A : ℝ) ^ (1 / 2 : ℝ) + 3) * Q
        ≤ ((A : ℝ) ^ (1 / 2 : ℝ) + 3) * (5 * (A : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ ≤ 20 * ((A : ℝ) ^ (1 / 100 : ℝ) * (A : ℝ) ^ (1 / 2 : ℝ)) := by nlinarith
      _ ≤ (A : ℝ) ^ (49 / 100 : ℝ) * ((A : ℝ) ^ (1 / 100 : ℝ) * (A : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = A := hsplit
  have hT : (A : ℝ) ^ (1 / 2 : ℝ) ≤ T := by
    have hge2 : 2 ≤ A / Q := by
      have : (2 : ℝ) < ((A / Q : ℕ) : ℝ) := by linarith
      exact_mod_cast this.le
    rw [hTdef]
    push_cast [hge2]
    linarith
  have hT0 : T₀ ≤ T := h3.trans hT
  have hTpos : (1 : ℝ) ≤ T := hsqrt1.trans hT
  have hQT : (Q : ℝ) ≤ (T : ℝ) ^ σ := by
    calc (Q : ℝ) ≤ 5 * (A : ℝ) ^ (16 * c) := hQ
      _ ≤ (A : ℝ) ^ (σ / 2 - 16 * c) * (A : ℝ) ^ (16 * c) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((A : ℝ) ^ (1 / 2 : ℝ)) ^ σ := by
          rw [← Real.rpow_add hApos, ← Real.rpow_mul hApos.le]; ring_nf
      _ ≤ (T : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) hT hσ.le
  -- the mantissa interval
  have hk1 : 1 ≤ k := by omega
  have hpowk : (0 : ℝ) < 10 ^ (k - 1) := by positivity
  have hU1r : (10 : ℝ) ^ (k - 1) ≤ U := by exact_mod_cast hU1
  have hU2r : (U : ℝ) + 1 ≤ 10 ^ k := by exact_mod_cast hU2
  have hUpos : (0 : ℝ) < U := lt_of_lt_of_le hpowk hU1r
  set lo := Real.logb 10 (U / 10 ^ (k - 1)) with hlodef
  set hi := Real.logb 10 ((U + 1) / 10 ^ (k - 1)) with hhidef
  have hlo0 : 0 ≤ lo := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hpowk]; linarith)
  have hhi1 : hi ≤ 1 := by
    rw [hhidef, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_one,
      div_le_iff₀ hpowk]
    calc (U : ℝ) + 1 ≤ 10 ^ k := hU2r
      _ = 10 * 10 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hℓeq : hi - lo = Real.log ((U + 1) / U) / Real.log 10 := by
    rw [hhidef, hlodef, Real.logb, Real.logb, ← sub_div, ← Real.log_div (by positivity)
      (by positivity)]
    congr 2
    field_simp
  have hℓlow : 1 / (9 * (10 : ℝ) ^ k) ≤ hi - lo := by
    rw [hℓeq]
    have hl : 1 / ((U : ℝ) + 1) ≤ Real.log ((U + 1) / U) := by
      have := log_ge_one_sub_inv (show (0 : ℝ) < (U + 1) / U by positivity)
      rw [inv_div] at this
      have e : 1 - (U : ℝ) / (U + 1) = 1 / (U + 1) := by
        rw [one_sub_div (by positivity : (U : ℝ) + 1 ≠ 0)]
        congr 1
        ring
      linarith
    have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl10]
    calc 1 / (9 * (10 : ℝ) ^ k) * Real.log 10 ≤ 1 / (9 * 10 ^ k) * 9 :=
          mul_le_mul_of_nonneg_left hlog10 (by positivity)
      _ = 1 / 10 ^ k := by field_simp
      _ ≤ 1 / ((U : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hU2r
      _ ≤ _ := hl
  have hℓT : (T : ℝ) ^ (-δ) ≤ hi - lo := by
    calc (T : ℝ) ^ (-δ) ≤ ((A : ℝ) ^ (1 / 2 : ℝ)) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hT (by linarith)
      _ = (A : ℝ) ^ (-(δ / 2)) := by rw [← Real.rpow_mul hApos.le]; ring_nf
      _ ≤ 1 / (9 * (A : ℝ) ^ (9 * c)) := by
          rw [le_div_iff₀ (by positivity)]
          have e : (A : ℝ) ^ (-(δ / 2)) * (9 * (A : ℝ) ^ (9 * c)) =
              9 / (A : ℝ) ^ (δ / 2 - 9 * c) := by
            rw [Real.rpow_sub hApos, Real.rpow_neg hApos.le]
            field_simp
          rw [e, div_le_one (by positivity)]
          exact h5
      _ ≤ 1 / (9 * (10 : ℝ) ^ k) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ hi - lo := hℓlow
  -- the base
  set a₀ := b % Q + Q * (A / Q + 1) with ha₀
  obtain ⟨t, ht, hnear⟩ := hmant T (by exact_mod_cast hT0) Q (Nat.one_le_iff_ne_zero.2 hQpos.ne')
    (by exact_mod_cast hQT) (fun t => Real.logb 10 2 * (4 * (F (a₀ + Q * t) : ℝ) + r))
    (fun m => hpoly a₀ Q m (Nat.one_le_iff_ne_zero.2 hQpos.ne')) ((lo + hi) / 2) (hi - lo) (by exact_mod_cast hℓT) (by linarith)
  set a := a₀ + Q * t with hadef
  have hAQ' : A < Q * (A / Q + 1) := by
    have := Nat.lt_mul_div_succ A hQpos
    linarith
  have haA : A ≤ a := by rw [hadef, ha₀]; omega
  have ha2A : a ≤ 2 * A := by
    have hbQ := Nat.mod_lt b hQpos
    have hge3 : 3 ≤ A / Q := by
      have : (3 : ℝ) < ((A / Q : ℕ) : ℝ) := by linarith
      exact_mod_cast this.le
    have htT : t + 3 ≤ A / Q := by rw [hTdef] at ht; omega
    have hQA : Q * (A / Q) ≤ A := Nat.mul_div_le A Q
    calc a = b % Q + Q * (A / Q + 1) + Q * t := rfl
      _ ≤ Q + Q * (A / Q + 1) + Q * (A / Q - 3) := by
          have : Q * t ≤ Q * (A / Q - 3) := Nat.mul_le_mul_left _ (by omega)
          omega
      _ = Q * (A / Q) + Q * (A / Q) - Q := by
          have : Q * (A / Q - 3) = Q * (A / Q) - 3 * Q := by
            rw [Nat.mul_sub]; ring
          rw [this]
          have h3Q : 3 * Q ≤ Q * (A / Q) := by nlinarith
          have e2 : Q * (A / Q + 1) = Q * (A / Q) + Q := by ring
          omega
      _ ≤ 2 * A := by omega
  have hab : a ≡ b [MOD Q] := by
    unfold Nat.ModEq
    rw [hadef, ha₀, show b % Q + Q * (A / Q + 1) + Q * t = b % Q + Q * (A / Q + 1 + t) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hFa : F a ≡ (tgt : ℤ) [ZMOD 5 ^ (4 * k + 1)] := (hcong a b _ hab).trans hb
  have hgrowa : (a : ℤ) ≤ 2 * F a := hgrow a (by
    have : (a₁ : ℝ) + 4 ≤ A := h6
    have : a₁ + 4 ≤ A := by exact_mod_cast this
    omega)
  have hF0 : 0 ≤ F a := by linarith [show (0 : ℤ) ≤ a from by positivity]
  set Fn := (F a).toNat with hFn
  have hFn' : (Fn : ℤ) = F a := Int.toNat_of_nonneg hF0
  have had : Fn ≡ tgt [MOD 5 ^ (4 * k + 1)] := by
    rw [← Int.natCast_modEq_iff, hFn']
    push_cast
    exact hFa
  have had' : Fn ≡ u₀ [MOD 5 ^ (3 * k + 1 + 1 - 1)] := by
    rw [show 3 * k + 1 + 1 - 1 = 3 * k + 1 by omega]
    exact (had.of_dvd (pow_dvd_pow 5 (by omega))).trans htgt_u0
  have hAd : A ≤ 2 * Fn := by
    have : (A : ℤ) ≤ 2 * (Fn : ℤ) := by rw [hFn']; linarith [show (A : ℤ) ≤ a by exact_mod_cast haA]
    exact_mod_cast this
  have hkA : 3 * k + 2 ≤ A := by
    have : (3 * k + 2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hNbig : 3 * k + 2 ≤ 4 * Fn + r := by omega
  have hend : 2 ^ (4 * Fn + r) % 10 ^ (3 * k + 2) = 2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2) :=
    two_pow_mod_of_modEq (j := 3 * k + 2) (by omega)
      (by rw [show 3 * k + 2 - 1 = 3 * k + 1 + 1 - 1 by omega]; exact had') hNbig hu₀big
  refine ⟨a, haA, ha2A, hF0, ?_, fun i hi' => ?_, ?_, ?_, ?_⟩
  · -- leading digits
    have hθ := logb_ten_two_ge
    have hN : (k : ℝ) + 2 ≤ Real.logb 10 2 * ((4 * Fn + r : ℕ) : ℝ) := by
      have : (A : ℝ) ≤ ((4 * Fn + r : ℕ) : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        have : 2 * A ≤ 4 * Fn + r := by omega
        have : ((2 * A : ℕ) : ℝ) ≤ ((4 * Fn + r : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      have hNpos : (0 : ℝ) ≤ ((4 * Fn + r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA4 : (4 : ℝ) ≤ A := by linarith [show (0 : ℝ) ≤ a₁ from Nat.cast_nonneg _]
      nlinarith
    refine beginsWith_of_dZ (c := (lo + hi) / 2) (ℓ := hi - lo) hk1 hU1 hU2
      (by rw [← hlodef]; ring) (by rw [← hhidef]; ring) hN ?_
    convert hnear using 3
    rw [← hFn', Int.toNat_natCast]
    push_cast
    ring
  · rw [← digit_mod_pow (show i < 3 * k + 2 by omega), hend]
    exact hdig i hi'
  · rw [← digit_mod_pow (show k + 1 < 3 * k + 2 by omega), hend]
    exact hdig0
  · rw [← div_pow_mod (a := 2 * k + 2) (b := k), show 2 * k + 2 + k = 3 * k + 2 by ring, hend]
    exact hVdig
  · exact kOnes_of_modEq (Nat.mod_lt _ (by positivity)) had


/-! ### Corollary 5.3 -/

lemma polyLead_P (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff)
    (r a₀ Q m : ℕ) (hQ : 1 ≤ Q) :
    PolyLead P.natDegree (4 * (P.leadingCoeff.toNat : ℕ) * m * Real.logb 10 2 *
      (Q : ℝ) ^ P.natDegree)
      (fun t => m * (Real.logb 10 2 * (4 * ((P.eval ((a₀ + Q * t : ℕ) : ℤ) : ℤ) : ℝ) + r))) := by
  set θ := Real.logb 10 2
  set PR := P.map (Int.castRingHom ℝ) with hPR
  set q : ℝ[X] := C (Q : ℝ) * X + C (a₀ : ℝ) with hq
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq1 : q.natDegree = 1 := natDegree_linear hQ0
  have hqlc : q.leadingCoeff = Q := leadingCoeff_linear hQ0
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hPRdeg : PR.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hPRlc : PR.leadingCoeff = (P.leadingCoeff : ℝ) := leadingCoeff_map_of_injective hinj P
  set R := PR.comp q with hR
  have hRdeg : R.natDegree = P.natDegree := by rw [hR, natDegree_comp, hq1, mul_one, hPRdeg]
  have hRlc' : R.leadingCoeff = (P.leadingCoeff : ℝ) * (Q : ℝ) ^ P.natDegree := by
    rw [hR, leadingCoeff_comp (by rw [hq1]; norm_num), hPRlc, hqlc, hPRdeg]
  have hRlc : R.coeff P.natDegree = (P.leadingCoeff : ℝ) * (Q : ℝ) ^ P.natDegree := by
    rw [← hRlc', leadingCoeff, hRdeg]
  set Rm := C ((m : ℝ) * θ * 4) * R + C ((m : ℝ) * θ * r) with hRm
  have hRmdeg : Rm.natDegree ≤ P.natDegree :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hRdeg.le)
      ((natDegree_C _).le.trans (Nat.zero_le _)))
  have hL : ((P.leadingCoeff.toNat : ℕ) : ℝ) = (P.leadingCoeff : ℝ) := by
    have := Int.toNat_of_nonneg hlc.le
    exact_mod_cast this
  have hRmc : Rm.coeff P.natDegree = 4 * (P.leadingCoeff.toNat : ℕ) * m * θ *
      (Q : ℝ) ^ P.natDegree := by
    rw [hRm, coeff_add, coeff_C_mul, coeff_C, hRlc, if_neg (by omega), add_zero, hL]
    ring
  have h := polyLead_of_poly _ Rm hRmdeg
  rw [hRmc] at h
  convert h using 1
  funext t
  rw [hRm, eval_add, eval_mul, eval_C, eval_C, hR, eval_comp, hq, eval_add, eval_mul, eval_C,
    eval_C, eval_X, show (Q : ℝ) * t + a₀ = ((a₀ + Q * t : ℕ) : ℝ) by push_cast; ring,
    hPR, eval_map_real]
  ring

lemma growth_P (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ a₁ : ℕ, ∀ a, a₁ ≤ a → (a : ℤ) ≤ 2 * P.eval (a : ℤ) := by
  rcases Nat.lt_or_ge 1 P.natDegree with h2 | h1
  · set Q2 : ℤ[X] := C 2 * P - X with hQ2
    have h2P : (C (2 : ℤ) * P).natDegree = P.natDegree := natDegree_C_mul (by norm_num)
    have hXd : (X : ℤ[X]).natDegree < (C (2 : ℤ) * P).natDegree := by rw [h2P, natDegree_X]; exact h2
    have hQd : Q2.natDegree = P.natDegree := by
      rw [hQ2, natDegree_sub_eq_left_of_natDegree_lt hXd, h2P]
    have hQlc : Q2.leadingCoeff = 2 * P.leadingCoeff := by
      rw [hQ2, leadingCoeff_sub_of_degree_lt (degree_lt_degree hXd), leadingCoeff_mul,
        leadingCoeff_C]
    obtain ⟨a₁, ha₁⟩ := eventually_ge_eval Q2 (by omega) (by rw [hQlc]; positivity) 0
    refine ⟨a₁, fun a ha => ?_⟩
    have h := ha₁ a ha
    have h' : (0 : ℤ) ≤ Q2.eval (a : ℤ) := by exact_mod_cast h
    rw [hQ2, eval_sub, eval_mul, eval_C, eval_X] at h'
    linarith
  · obtain ⟨α, β, hP⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
    have hα : α ≠ 0 := by
      intro h0
      rw [hP, h0] at hdeg
      simp at hdeg
    have hαlc : P.leadingCoeff = α := by rw [hP]; exact leadingCoeff_linear hα
    have hα1 : 1 ≤ α := by rw [← hαlc]; exact hlc
    refine ⟨2 * β.natAbs, fun a ha => ?_⟩
    rw [hP, eval_add, eval_mul, eval_C, eval_C, eval_X]
    have hβ : -(β.natAbs : ℤ) ≤ β := by
      rcases Int.natAbs_eq β with h | h <;> omega
    have ha' : (2 * β.natAbs : ℤ) ≤ a := by exact_mod_cast ha
    have ha0 : (0 : ℤ) ≤ a := by positivity
    nlinarith

lemma cong_P (P : ℤ[X]) (a a' n : ℕ) (h : a ≡ a' [MOD 5 ^ n]) :
    P.eval (a : ℤ) ≡ P.eval (a' : ℤ) [ZMOD 5 ^ n] := by
  rw [Int.modEq_iff_dvd]
  have h1 : ((5 ^ n : ℕ) : ℤ) ∣ (a' : ℤ) - a := (Nat.modEq_iff_dvd).1 h
  push_cast at h1
  exact h1.trans (sub_dvd_eval_sub (a' : ℤ) a P)

/-- The residues of `P(a₀)`, through the good point `x₀`. -/
lemma intCast_eval_eq (P : ℤ[X]) (M : ℕ) (x₀ : ℤ_[5]) :
    ((P.eval ((zrep M x₀ : ℕ) : ℤ) : ℤ) : ZMod (5 ^ M)) = PadicInt.toZModPow M (pv P x₀) := by
  rw [toZModPow_pv, show PadicInt.toZModPow M x₀ = ((zrep M x₀ : ℕ) : ZMod (5 ^ M)) by
    simp [zrep], eval_map, show ((zrep M x₀ : ℕ) : ZMod (5 ^ M)) =
      Int.castRingHom (ZMod (5 ^ M)) ((zrep M x₀ : ℕ) : ℤ) by simp, eval₂_at_apply]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Corollary 5.3**, assuming the Baker–Wüstholz bound. Let `P ∈ ℤ[X]` have positive degree and
positive leading coefficient, and suppose `P(x)` is an ordinary nonnegative integer at every
5-adic critical point. Then either a fixed number of trailing digits forces a zero in
`2^(4P(a) + r)` for all large `a`, or the four conclusions of Corollary 5.2 hold with `P(a)` in
place of `a^d`. -/
theorem cor_5_3 (hB : BakerBound) (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff)
    (hcrit : ∀ x : ℤ_[5], pv (derivative P) x = 0 → ∃ m : ℕ, pv P x = m) {r : ℕ} (hr : r < 4) :
    (∃ K a₀ : ℕ, ∀ a, a₀ ≤ a → ∃ i < K, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i = 0) ∨
    (∃ c : ℝ, 0 < c ∧ ∃ A₀ : ℝ, ∀ A : ℕ, A₀ ≤ A →
      ∀ U V : ℕ, 10 ^ (⌊c * Real.log A⌋₊ - 1) ≤ U → U < 10 ^ ⌊c * Real.log A⌋₊ →
        V < 10 ^ ⌊c * Real.log A⌋₊ →
        ∃ a : ℕ, A ≤ a ∧ a ≤ 2 * A ∧ 0 ≤ P.eval (a : ℤ) ∧
          BeginsWith U (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) ∧
          (∀ i < ⌊c * Real.log A⌋₊ + 1, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i ≠ 0) ∧
          digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) (⌊c * Real.log A⌋₊ + 1) = 0 ∧
          2 ^ (4 * (P.eval (a : ℤ)).toNat + r) / 10 ^ (2 * ⌊c * Real.log A⌋₊ + 2) %
            10 ^ ⌊c * Real.log A⌋₊ = V ∧
          KOnesBase5 (P.eval (a : ℤ)).toNat ⌊c * Real.log A⌋₊) := by
  by_cases hforce : ∃ K a₀ : ℕ, ∀ a, a₀ ≤ a →
      ∃ i < K, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i = 0
  · exact Or.inl hforce
  right
  have hfail : ∀ K a₀ : ℕ, ∃ a ≥ a₀, ∀ i < K, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i ≠ 0 := by
    intro K a₀
    by_contra h
    push Not at h
    exact hforce ⟨K, a₀, fun a ha => h a ha⟩
  obtain ⟨x₀, hstab, hder⟩ := exists_good_point P hdeg hlc hcrit hr hfail
  -- a precision at which `P'(x₀)` is nonzero
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, PadicInt.toZModPow n₀ (pv (derivative P) x₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply hder
    rw [← PadicInt.ext_of_toZModPow]
    intro n
    rw [h n, map_zero]
  set M := 2 * n₀ + 1 with hM
  set a0 : ℕ := zrep M x₀ with ha0
  have hP'a0 : ¬ ((5 : ℤ) ^ n₀ ∣ (derivative P).eval (a0 : ℤ)) := by
    intro h
    apply hn₀
    rw [← PadicInt.cast_toZModPow n₀ M (by omega), ← intCast_eval_eq, ZMod.cast_intCast
      (pow_dvd_pow 5 (by omega)), ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  have hne : (derivative P).eval (a0 : ℤ) ≠ 0 := fun h => hP'a0 (h ▸ dvd_zero _)
  obtain ⟨v, m, hm5, hvm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hne) 5 (by norm_num)
  set c : ℤ := if 0 ≤ (derivative P).eval (a0 : ℤ) then (m : ℤ) else -(m : ℤ) with hc
  have hc5 : ¬ (5 : ℤ) ∣ c := by
    rw [hc]
    split_ifs
    · exact fun h => hm5 (by exact_mod_cast h)
    · exact fun h => hm5 (by have := Int.dvd_neg.1 h; exact_mod_cast this)
  have hP' : (derivative P).eval (a0 : ℤ) = 5 ^ v * c := by
    rw [hc]
    split_ifs with h0
    · rw [← Int.natAbs_of_nonneg h0, hvm]; push_cast; ring
    · push Not at h0
      rw [← neg_neg ((derivative P).eval (a0 : ℤ)), ← Int.natAbs_of_nonneg (by linarith :
        0 ≤ -(derivative P).eval (a0 : ℤ)), Int.natAbs_neg, hvm]
      push_cast; ring
  have hv : v < n₀ := by
    by_contra hv
    push Not at hv
    exact hP'a0 (by rw [hP']; exact Dvd.dvd.mul_right (pow_dvd_pow 5 hv) c)
  -- the oracle
  have horacle : ∀ k, M + 2 ≤ k → ∀ V, V < 10 ^ k → ∃ u₀ : ℕ, 3 * k + 2 ≤ 4 * u₀ + r ∧
      (∀ i < k + 1, digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) i ≠ 0) ∧
      digit (2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2)) (k + 1) = 0 ∧
      2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2) / 10 ^ (2 * k + 2) % 10 ^ k = V ∧
      ∃ b : ℕ, (fun a : ℕ => P.eval (a : ℤ)) b ≡
        ((u₀ % 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k : ℕ) : ℤ) [ZMOD 5 ^ (4 * k + 1)] := by
    intro k hk V hV
    set uc := zrep (k - 1) (pv P x₀) with huc
    have hbase : ∀ u, u ≡ uc [MOD 5 ^ (k - 1)] → k - 1 + 1 ≤ 4 * u + r →
        ZeroFreeWord (k - 1 + 1) (2 ^ (4 * u + r) % 10 ^ (k - 1 + 1)) := by
      intro u hu hbig
      rw [show k - 1 + 1 = k by omega] at hbig ⊢
      rw [ending_eq_sexp (by omega) hu hbig]
      exact hstab k (by omega)
    obtain ⟨u₀, hu₀c, hu₀big, hdig, hdig0, hVdig⟩ :=
      exists_ending hr (by omega : 1 ≤ k - 1) (by omega : k - 1 + 1 ≤ k) hV hbase
    refine ⟨u₀, hu₀big, hdig, hdig0, hVdig, ?_⟩
    set tgt := u₀ % 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k with htgt
    have htgt_u0 : tgt ≡ u₀ [MOD 5 ^ (3 * k + 1)] := by
      unfold Nat.ModEq
      rw [htgt, Nat.add_mul_mod_self_left, Nat.mod_mod]
    -- `tgt ≡ P(a₀) (mod 5^(2v+1))`
    have hs : 2 * v + 1 ≤ M := by omega
    have hw : ((tgt : ℕ) : ℤ) ≡ P.eval (a0 : ℤ) [ZMOD 5 ^ (2 * v + 1)] := by
      have h1 : tgt ≡ uc [MOD 5 ^ (2 * v + 1)] :=
        ((htgt_u0.of_dvd (pow_dvd_pow 5 (by omega))).trans
          (hu₀c.of_dvd (pow_dvd_pow 5 (by omega))))
      have h2 : uc ≡ zrep (2 * v + 1) (pv P x₀) [MOD 5 ^ (2 * v + 1)] := by
        rw [huc, zrep_mod (show 2 * v + 1 ≤ k - 1 by omega) (pv P x₀)]
        exact (Nat.mod_modEq _ _).symm
      have h3 : ((zrep (2 * v + 1) (pv P x₀) : ℕ) : ℤ) ≡ P.eval (a0 : ℤ) [ZMOD 5 ^ (2 * v + 1)] := by
        have e1 : ((P.eval (a0 : ℤ) : ℤ) : ZMod (5 ^ (2 * v + 1))) =
            PadicInt.toZModPow (2 * v + 1) (pv P x₀) := by
          rw [← PadicInt.cast_toZModPow (2 * v + 1) M hs, ← intCast_eval_eq,
            ZMod.cast_intCast (pow_dvd_pow 5 hs)]
        have e2 : (((zrep (2 * v + 1) (pv P x₀) : ℕ) : ℤ) : ZMod (5 ^ (2 * v + 1))) =
            PadicInt.toZModPow (2 * v + 1) (pv P x₀) := by
          simp [zrep]
        rw [show (5 : ℤ) ^ (2 * v + 1) = ((5 ^ (2 * v + 1) : ℕ) : ℤ) by push_cast; ring,
          ← ZMod.intCast_eq_intCast_iff, e1, e2]
      have h12 := (h1.trans h2)
      rw [← Int.natCast_modEq_iff] at h12
      push_cast at h12
      exact h12.trans h3
    obtain ⟨y, hy⟩ := hensel_fill P (a0 : ℤ) v c hc5 hP' (4 * k + 1 - (2 * v + 1)) _ hw
    refine ⟨a0 + 5 ^ (v + 1) * y, ?_⟩
    have e : 2 * v + 1 + (4 * k + 1 - (2 * v + 1)) = 4 * k + 1 := by omega
    rw [e] at hy
    show P.eval (((a0 + 5 ^ (v + 1) * y : ℕ)) : ℤ) ≡ ((tgt : ℕ) : ℤ) [ZMOD 5 ^ (4 * k + 1)]
    push_cast
    exact hy
  obtain ⟨a₁, hgrow⟩ := growth_P P hdeg hlc
  have hL1 : 1 ≤ P.leadingCoeff.toNat := by omega
  exact assembly hB hdeg hL1 (fun a : ℕ => P.eval (a : ℤ)) hr
    (fun a₀ Q m hQ => polyLead_P P hdeg hlc r a₀ Q m hQ) a₁ hgrow (fun a a' n h => cong_P P a a' n h)
    (M + 2) horacle

end ZeroFreePowers
