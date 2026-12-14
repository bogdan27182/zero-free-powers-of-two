import ZeroFreePowers.Equidist
import ZeroFreePowers.Cor52Ending

/-!
# Corollary 5.2 (conditional on Baker–Wüstholz)

Fix `d` with `K(d) = ∞`. Assuming `BakerBound`, there are `c > 0` and `r ∈ {0, 3}` such that for
all large `A`, with `k = ⌊c log A⌋`, every `k`-digit leading word `U` and every `k`-digit word `V`,
some `a ∈ [A, 2A]` has: `2^(4a^d + r)` begins with `U`, its first zero from the right is at place
`k + 2`, `V` occupies places `2k + 3, …, 3k + 2`, and `a^d` has `k` consecutive ones in base five.
-/

namespace ZeroFreePowers

open Filter Topology

/-- `x` begins with the word `U`. -/
def BeginsWith (U x : ℕ) : Prop := ∃ e, U * 10 ^ e ≤ x ∧ x < (U + 1) * 10 ^ e

lemma ten_rpow_mul_logb (N : ℕ) : (10 : ℝ) ^ (Real.logb 10 2 * N) = 2 ^ N := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]

/-- The mantissa interval of a leading word gives the leading digits. -/
lemma beginsWith_of_dZ {N U k : ℕ} (hk : 1 ≤ k) (hU1 : 10 ^ (k - 1) ≤ U) (hU2 : U < 10 ^ k)
    {c ℓ : ℝ} (hlo : c - ℓ / 2 = Real.logb 10 (U / 10 ^ (k - 1)))
    (hhi : c + ℓ / 2 = Real.logb 10 ((U + 1) / 10 ^ (k - 1)))
    (hN : (k : ℝ) + 2 ≤ Real.logb 10 2 * N)
    (h : dZ (Real.logb 10 2 * N - c) < ℓ / 2) : BeginsWith U (2 ^ N) := by
  have hpow : (0 : ℝ) < 10 ^ (k - 1) := by positivity
  have hUpos : (0 : ℝ) < U := by
    have : (1 : ℝ) ≤ 10 ^ (k - 1) := one_le_pow₀ (by norm_num)
    have : ((10 ^ (k - 1) : ℕ) : ℝ) ≤ U := by exact_mod_cast hU1
    push_cast at this
    linarith
  have hhi1 : c + ℓ / 2 ≤ 1 := by
    rw [hhi, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_one,
      div_le_iff₀ hpow]
    have : (U : ℝ) + 1 ≤ 10 ^ k := by exact_mod_cast hU2
    calc (U : ℝ) + 1 ≤ 10 ^ k := this
      _ = 10 * 10 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  set x := Real.logb 10 2 * N - c with hx
  set n := round x with hn
  have hw : |x - n| < ℓ / 2 := h
  have hw1 := (abs_lt.1 hw).1
  have hw2 := (abs_lt.1 hw).2
  -- `n ≥ k`
  have hnk : (k : ℤ) ≤ n := by
    have : x - 1 / 2 ≤ (n : ℝ) := by
      have := abs_sub_round x
      rw [abs_le] at this
      linarith [this.1, this.2]
    have hℓ : 0 < ℓ := by linarith [abs_nonneg (x - n)]
    have : (k : ℝ) < n + 1 := by linarith
    have : (k : ℤ) < n + 1 := by exact_mod_cast this
    omega
  set e := (n - (k - 1 : ℕ)).toNat with he
  have hne : (n : ℝ) = e + (k - 1 : ℕ) := by
    have : (e : ℤ) = n - (k - 1 : ℕ) := by rw [he]; apply Int.toNat_of_nonneg; omega
    have : (n : ℝ) = ((e : ℤ) : ℝ) + ((k - 1 : ℕ) : ℤ) := by
      rw [this]; push_cast; ring
    rw [this]; push_cast; ring
  -- `2^N = 10^e 10^(k-1) 10^(c + w)`
  have h2N : (2 : ℝ) ^ N = 10 ^ e * 10 ^ (k - 1) * (10 : ℝ) ^ (c + (x - n)) := by
    rw [← ten_rpow_mul_logb, ← Real.rpow_natCast 10 e, ← Real.rpow_natCast 10 (k - 1),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← hne, hx]
    ring_nf
  have hmid1 : (U : ℝ) / 10 ^ (k - 1) < (10 : ℝ) ^ (c + (x - n)) := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num) (by positivity :
      (0 : ℝ) < U / 10 ^ (k - 1)), ← hlo]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hmid2 : (10 : ℝ) ^ (c + (x - n)) < ((U : ℝ) + 1) / 10 ^ (k - 1) := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num) (by positivity :
      (0 : ℝ) < (U + 1) / 10 ^ (k - 1)), ← hhi]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  refine ⟨e, ?_, ?_⟩
  · have : (U : ℝ) * 10 ^ e < 2 ^ N := by
      rw [h2N]
      have h10e : (0 : ℝ) < 10 ^ e := by positivity
      calc (U : ℝ) * 10 ^ e = 10 ^ e * 10 ^ (k - 1) * ((U : ℝ) / 10 ^ (k - 1)) := by
            field_simp
        _ < 10 ^ e * 10 ^ (k - 1) * (10 : ℝ) ^ (c + (x - n)) :=
            mul_lt_mul_of_pos_left hmid1 (by positivity)
    exact_mod_cast this.le
  · have : (2 : ℝ) ^ N < ((U : ℝ) + 1) * 10 ^ e := by
      rw [h2N]
      calc 10 ^ e * 10 ^ (k - 1) * (10 : ℝ) ^ (c + (x - n))
          < 10 ^ e * 10 ^ (k - 1) * (((U : ℝ) + 1) / 10 ^ (k - 1)) :=
            mul_lt_mul_of_pos_left hmid2 (by positivity)
        _ = ((U : ℝ) + 1) * 10 ^ e := by field_simp
    exact_mod_cast this

/-- The data of a surviving center (Theorem 5.1, infinite case). -/
lemma center_data {d : ℕ} (hd0 : d ≠ 0) (h100 : ¬ 100 ∣ d) (h37 : ¬ (¬ 4 ∣ d ∧ 5 ^ 37 ∣ d)) :
    ∃ r s uc : ℕ, (r = 0 ∨ r = 3) ∧ 1 ≤ s ∧ s ≤ 37 ∧
      (∀ u, u ≡ uc [MOD 5 ^ s] → s + 1 ≤ 4 * u + r →
        ZeroFreeWord (s + 1) (2 ^ (4 * u + r) % 10 ^ (s + 1))) ∧
      (∀ N w, s ≤ N → w ≡ uc [MOD 5 ^ s] → ∃ b, b ^ d ≡ w [MOD 5 ^ N]) := by
  set t := padicValNat 5 d with htdef
  have hpow : 5 ^ t ∣ d := pow_padicValNat_dvd
  by_cases h4 : 4 ∣ d
  · have ht1 : t ≤ 1 := by
      by_contra ht2
      exact h100 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 25) h4
        ((pow_dvd_pow 5 (show 2 ≤ t by omega)).trans hpow))
    refine ⟨3, 1 + t, 1, Or.inr rfl, by omega, by omega, fun u hu hl =>
      base_one (by omega) (by omega) hu hl, fun N w hN hw =>
      exists_pow_modEq_one hd0 hN hw⟩
  · have ht36 : t ≤ 36 := by
      by_contra ht
      exact h37 ⟨h4, (pow_dvd_pow 5 (show 37 ≤ t by omega)).trans hpow⟩
    set U := 5 ^ 38 - 1 + 5 ^ 38 with hUdef
    have hU1 : U + 1 ≡ 0 [MOD 5 ^ (1 + t)] := by
      apply Nat.modEq_zero_iff_dvd.2
      have hU2 : U + 1 = 2 * 5 ^ 38 := by
        have : 1 ≤ 5 ^ 38 := Nat.one_le_pow _ _ (by norm_num)
        rw [hUdef]; omega
      rw [hU2]
      exact Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) 2
    refine ⟨0, 1 + t, U, Or.inl rfl, by omega, by omega, fun u hu hl =>
      base_neg (by omega) (by omega) hu hl, fun N w hN hw =>
      exists_pow_modEq_neg_one hd0 h4 hN ((hw.add_right 1).trans hU1)⟩

lemma logb_ten_two_ge : (3 / 10 : ℝ) ≤ Real.logb 10 2 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  by_contra hlt
  push Not at hlt
  have h : ((10 : ℝ) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) = 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
  rw [h] at this
  norm_num at this

lemma log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at this
  linarith

lemma div_pow_mod {x a b : ℕ} : x % 10 ^ (a + b) / 10 ^ a % 10 ^ b = x / 10 ^ a % 10 ^ b := by
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]

lemma pow_le_rpow_of_le_log {base A c : ℝ} {k : ℕ} (hb : 1 ≤ base) (hA : 1 ≤ A)
    (hk : (k : ℝ) ≤ c * Real.log A) {e : ℝ} (he : Real.log base ≤ e) (hc : 0 ≤ c) :
    base ^ k ≤ A ^ (e * c) := by
  have hb0 : 0 < base := by linarith
  have hlb : 0 ≤ Real.log base := Real.log_nonneg hb
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  calc Real.log base * k ≤ Real.log base * (c * Real.log A) := mul_le_mul_of_nonneg_left hk hlb
    _ ≤ e * (c * Real.log A) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = Real.log A * (e * c) := by ring

set_option maxHeartbeats 4000000 in
/-- **Corollary 5.2**, assuming the Baker–Wüstholz bound (`BakerBound`). -/
theorem cor_5_2 (hB : BakerBound) {d : ℕ} (hd0 : d ≠ 0) (h100 : ¬ 100 ∣ d)
    (h37 : ¬ (¬ 4 ∣ d ∧ 5 ^ 37 ∣ d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ, (r = 0 ∨ r = 3) ∧ ∃ A₀ : ℝ, ∀ A : ℕ, A₀ ≤ A →
      ∀ U V : ℕ, 10 ^ (⌊c * Real.log A⌋₊ - 1) ≤ U → U < 10 ^ ⌊c * Real.log A⌋₊ →
        V < 10 ^ ⌊c * Real.log A⌋₊ →
        ∃ a : ℕ, A ≤ a ∧ a ≤ 2 * A ∧ BeginsWith U (2 ^ (4 * a ^ d + r)) ∧
          (∀ i < ⌊c * Real.log A⌋₊ + 1, digit (2 ^ (4 * a ^ d + r)) i ≠ 0) ∧
          digit (2 ^ (4 * a ^ d + r)) (⌊c * Real.log A⌋₊ + 1) = 0 ∧
          2 ^ (4 * a ^ d + r) / 10 ^ (2 * ⌊c * Real.log A⌋₊ + 2) % 10 ^ ⌊c * Real.log A⌋₊ = V ∧
          KOnesBase5 (a ^ d) ⌊c * Real.log A⌋₊ := by
  obtain ⟨r, s, uc, hr03, hs1, hs37, hbase, hcoset⟩ := center_data hd0 h100 h37
  have hr : r < 4 := by rcases hr03 with h | h <;> omega
  obtain ⟨σ, δ, hσ, hδ, T₀, hmant⟩ := exists_mantissa_poly hB (Nat.one_le_iff_ne_zero.2 hd0)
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
  have e1 : ∀ᶠ A : ℝ in atTop, 38 ≤ c * Real.log A :=
    (Real.tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop 38
  have e2 : ∀ᶠ A : ℝ in atTop, (20 : ℝ) ≤ A ^ (49 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 20
  have e3 : ∀ᶠ A : ℝ in atTop, T₀ ≤ A ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop T₀
  have e4 : ∀ᶠ A : ℝ in atTop, (5 : ℝ) ≤ A ^ (σ / 2 - 16 * c) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 5
  have e5 : ∀ᶠ A : ℝ in atTop, (9 : ℝ) ≤ A ^ (δ / 2 - 9 * c) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 9
  have e6 : ∀ᶠ A : ℝ in atTop, (3 : ℝ) ≤ A := eventually_ge_atTop 3
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  refine ⟨c, hc, r, hr03, A₀, fun A hA U V hU1 hU2 hV => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA₀ A hA
  set k := ⌊c * Real.log A⌋₊ with hkdef
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hApos : (0 : ℝ) < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hk38 : 38 ≤ k := Nat.le_floor (by push_cast; linarith)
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
  obtain ⟨u₀, hu₀c, hu₀big, hdig, hdig0, hVdig⟩ :=
    exists_ending hr hs1 (by omega : s + 1 ≤ k) hV hbase
  set tgt := u₀ % 5 ^ (3 * k + 1) + 5 ^ (3 * k + 1) * rep5 k with htgt
  have htgt_u0 : tgt ≡ u₀ [MOD 5 ^ (3 * k + 1)] := by
    unfold Nat.ModEq
    rw [htgt, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have htgt_c : tgt ≡ uc [MOD 5 ^ s] :=
    (htgt_u0.of_dvd (pow_dvd_pow 5 (by omega))).trans hu₀c
  obtain ⟨b, hb⟩ := hcoset (4 * k + 1) tgt (by omega) htgt_c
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
    (by exact_mod_cast hQT) a₀ r ((lo + hi) / 2) (hi - lo) (by exact_mod_cast hℓT)
    (by linarith)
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
  have had : a ^ d ≡ tgt [MOD 5 ^ (4 * k + 1)] := (hab.pow d).trans hb
  have had' : a ^ d ≡ u₀ [MOD 5 ^ (3 * k + 1 + 1 - 1)] := by
    rw [show 3 * k + 1 + 1 - 1 = 3 * k + 1 by omega]
    exact (had.of_dvd (pow_dvd_pow 5 (by omega))).trans htgt_u0
  have hAd : A ≤ a ^ d := haA.trans (Nat.le_self_pow hd0 a)
  have hkA : 3 * k + 2 ≤ A := by
    have : (3 * k + 2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hNbig : 3 * k + 2 ≤ 4 * a ^ d + r := by omega
  have hend : 2 ^ (4 * a ^ d + r) % 10 ^ (3 * k + 2) = 2 ^ (4 * u₀ + r) % 10 ^ (3 * k + 2) :=
    two_pow_mod_of_modEq (j := 3 * k + 2) (by omega)
      (by rw [show 3 * k + 2 - 1 = 3 * k + 1 + 1 - 1 by omega]; exact had') hNbig hu₀big
  refine ⟨a, haA, ha2A, ?_, fun i hi' => ?_, ?_, ?_, ?_⟩
  · -- leading digits
    have hθ := logb_ten_two_ge
    have hN : (k : ℝ) + 2 ≤ Real.logb 10 2 * ((4 * a ^ d + r : ℕ) : ℝ) := by
      have : (A : ℝ) ≤ ((4 * a ^ d + r : ℕ) : ℝ) / 4 := by
        rw [le_div_iff₀ (by norm_num)]
        have : 4 * A ≤ 4 * a ^ d + r := by omega
        have : ((4 * A : ℕ) : ℝ) ≤ ((4 * a ^ d + r : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      have hNpos : (0 : ℝ) ≤ ((4 * a ^ d + r : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine beginsWith_of_dZ (c := (lo + hi) / 2) (ℓ := hi - lo) hk1 hU1 hU2
      (by rw [← hlodef]; ring) (by rw [← hhidef]; ring) hN ?_
    convert hnear using 3
    push_cast
    ring
  · rw [← digit_mod_pow (show i < 3 * k + 2 by omega), hend]
    exact hdig i hi'
  · rw [← digit_mod_pow (show k + 1 < 3 * k + 2 by omega), hend]
    exact hdig0
  · rw [← div_pow_mod (a := 2 * k + 2) (b := k), show 2 * k + 2 + k = 3 * k + 2 by ring, hend]
    exact hVdig
  · exact kOnes_of_modEq (Nat.mod_lt _ (by positivity)) had

end ZeroFreePowers
