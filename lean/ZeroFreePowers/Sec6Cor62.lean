import ZeroFreePowers.Sec6Bulk

/-!
# Corollary 6.2 (word frequencies in the last `L^(3/2-ε)` digits), from Lemma 6.4

`cor_6_2`: fix `0 < κ < 1`, `d ≥ 1`, `0 < δ ≤ 1`, `0 < ε < 1/2`, and assume Lemma 6.4 for `κ`.
Put `T = ⌊L^(3/2 - ε)⌋`. Outside at most `C exp(-c' L^(2ε))` times the size of the class, every
power `2^n` in a class modulo `P_k` has at least `T` digits and every `d`-digit word has
frequency within `δ` of `10^-d` among the starts in its last `T` digits.

The last `T` digits are covered, down to a fraction `2^-R ≤ δ/8` of `T`, by the windows
`[J_i, 2 J_i)`, `J_i = ⌊T/2^(i+1)⌋`; Theorem 6.1 applies to each with `A_i = J_i / L`.
-/

namespace ZeroFreePowers

open Finset

/-- A polynomial in `L` against `exp(-c L^(2ε))`. -/
lemma pow_mul_exp_le {L c ε : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hε : 0 < ε) :
    L ^ ((3 : ℝ) / 2) * Real.exp (-(c * L ^ (2 * ε))) ≤
      (2 / c) ^ ⌈3 / (4 * ε)⌉₊ * (⌈3 / (4 * ε)⌉₊).factorial * Real.exp (-(c / 2 * L ^ (2 * ε))) := by
  set k := ⌈3 / (4 * ε)⌉₊ with hk
  set y := L ^ (2 * ε) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hL (by positivity)
  have hk' : 3 / (4 * ε) ≤ k := Nat.le_ceil _
  have hLk : L ^ ((3 : ℝ) / 2) ≤ y ^ k := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hL
    rw [div_le_iff₀ (by positivity)] at hk'
    nlinarith
  have hfac := Real.pow_div_factorial_le_exp (x := c / 2 * y) (by positivity) k
  have hyk : y ^ k ≤ (2 / c) ^ k * k.factorial * Real.exp (c / 2 * y) := by
    have e : y ^ k = (2 / c) ^ k * (c / 2 * y) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at hfac
    linarith
  calc L ^ ((3 : ℝ) / 2) * Real.exp (-(c * y))
      ≤ ((2 / c) ^ k * k.factorial * Real.exp (c / 2 * y)) * Real.exp (-(c * y)) :=
        mul_le_mul_of_nonneg_right (hLk.trans hyk) (Real.exp_pos _).le
    _ = (2 / c) ^ k * k.factorial * Real.exp (-(c / 2 * y)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 8000000 in
/-- **Corollary 6.2**, from Lemma 6.4. -/
theorem cor_6_2 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ c' C : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
          ¬ GoodBulk d δ ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ (2 ^ n))).card : ℝ) ≤
        C * Real.exp (-(c' * L5 X ^ (2 * ε))) *
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨A₀, c, C, hc, X₀, h61⟩ := thm_6_1 hκ0 hκ1 h64 hd (δ := δ / 2) (by positivity)
    (by linarith)
  set R := Nat.log 2 ⌈8 / δ⌉₊ + 1 with hR
  have hR8 : 8 / δ ≤ 2 ^ R := by
    have h1 : ⌈8 / δ⌉₊ < 2 ^ R := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 8 / δ ≤ ⌈8 / δ⌉₊ := Nat.le_ceil _
    have h3 : ((⌈8 / δ⌉₊ : ℕ) : ℝ) < ((2 ^ R : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  set A₁ := max A₀ 1 with hA₁
  have hA₁1 : 1 ≤ A₁ := le_max_right _ _
  set k := ⌈3 / (4 * ε)⌉₊ with hk
  set C' := R * max C 0 * ((2 / c) ^ k * k.factorial) with hC'
  have hε' : 0 < 1 / 2 - ε := by linarith
  set L₀ := max (8 * (R * d + 1) / δ + 2 * d + 2) (((2 : ℝ) ^ R * (A₁ + d + 3)) ^ (1 / (1 / 2 - ε)))
    with hL₀
  refine ⟨c / 2, C', by positivity, max X₀ ⌈(5 : ℝ) ^ L₀⌉₊, fun X hX N₀ a => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ L₀ ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  set L := L5 X with hLdef
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef]; unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ 8 * (R * d + 1) / δ + 2 * d + 2 := by
      have : 0 ≤ 8 * (R * d + 1) / δ := by positivity
      linarith
    linarith [le_max_left (8 * (R * d + 1) / δ + 2 * d + 2)
      (((2 : ℝ) ^ R * (A₁ + d + 3)) ^ (1 / (1 / 2 - ε)))]
  have hL0 : 0 < L := by linarith
  have hLa : 8 * (R * d + 1) / δ + 2 * d + 2 ≤ L := le_trans (le_max_left _ _) hLL₀
  have hLb : ((2 : ℝ) ^ R * (A₁ + d + 3)) ^ (1 / (1 / 2 - ε)) ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpow : (2 : ℝ) ^ R * (A₁ + d + 3) ≤ L ^ (1 / 2 - ε) :=
    le_rpow_of_rpow_inv_le hε' (by positivity) hLb
  -- the length `T`
  set T := ⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ with hT
  have hsplit : L ^ ((3 : ℝ) / 2 - ε) = L * L ^ (1 / 2 - ε) := by
    rw [show (3 : ℝ) / 2 - ε = 1 + (1 / 2 - ε) by ring, Real.rpow_add hL0, Real.rpow_one]
  have hTle : (T : ℝ) ≤ L ^ ((3 : ℝ) / 2 - ε) := Nat.floor_le (by positivity)
  have hTge : L ^ ((3 : ℝ) / 2 - ε) - 1 < T := Nat.sub_one_lt_floor _
  have hLp1 : 1 ≤ L ^ (1 / 2 - ε) := Real.one_le_rpow hL1 hε'.le
  have hTL : L - 1 < T := by nlinarith
  -- the windows
  have hJR : ∀ i < R, A₁ * L + d ≤ ((T / 2 ^ (i + 1) : ℕ) : ℝ) := by
    intro i hi
    have hmono : T / 2 ^ R ≤ T / 2 ^ (i + 1) :=
      Nat.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have hfl : (T : ℝ) / 2 ^ R - 1 ≤ ((T / 2 ^ R : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := T) (show 0 < 2 ^ R by positivity)
      have h' : (T : ℝ) < ((T / 2 ^ R : ℕ) : ℝ) * 2 ^ R + 2 ^ R := by exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have hmono' : ((T / 2 ^ R : ℕ) : ℝ) ≤ ((T / 2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hmono
    have h2R : (0 : ℝ) < 2 ^ R := by positivity
    have hTR : L * (A₁ + d + 3) - 1 / 2 ^ R ≤ (T : ℝ) / 2 ^ R := by
      have : L * ((2 : ℝ) ^ R * (A₁ + d + 3)) - 1 ≤ T := by
        have := mul_le_mul_of_nonneg_left hLpow hL0.le
        rw [hsplit] at hTge
        linarith
      rw [le_div_iff₀ h2R]
      have e : (L * (A₁ + d + 3) - 1 / 2 ^ R) * 2 ^ R = L * ((2 : ℝ) ^ R * (A₁ + d + 3)) - 1 := by
        field_simp
      rw [e]; exact this
    have h1R : 1 / (2 : ℝ) ^ R ≤ 1 := by
      rw [div_le_one h2R]; exact one_le_pow₀ (by norm_num)
    have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hJd : ∀ i < R, d ≤ T / 2 ^ (i + 1) := by
    intro i hi
    have := hJR i hi
    have : (d : ℝ) ≤ ((T / 2 ^ (i + 1) : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  -- Theorem 6.1 on each window
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set Ccl := (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) =
    a % period (kOf κ X))).card : ℝ) with hCcl
  have hCcl0 : 0 ≤ Ccl := Nat.cast_nonneg _
  have hwin : ∀ i < R, (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) =
      a % period (kOf κ X) ∧ ¬ GoodWindow d (δ / 2) (T / 2 ^ (i + 1)) (2 ^ n))).card : ℝ) ≤
      Cp * L ^ ((3 : ℝ) / 2) * Real.exp (-(c * L ^ (2 * ε))) * Ccl := by
    intro i hi
    set Ji := T / 2 ^ (i + 1) with hJi
    set Ai := (Ji : ℝ) / L with hAi
    have hJiA : JOf Ai X = Ji := by
      unfold JOf
      rw [← hLdef, hAi, div_mul_cancel₀ _ hL0.ne', Nat.floor_natCast]
    have hJiT : (Ji : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T _
    have hJi_pos : (0 : ℝ) < Ji := by
      have := hJR i hi
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hAi0 : A₀ ≤ Ai := by
      rw [hAi, le_div_iff₀ hL0]
      have := hJR i hi
      have : A₀ ≤ A₁ := le_max_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hJiL : (Ji : ℝ) ≤ L ^ ((3 : ℝ) / 2) := by
      have : L ^ ((3 : ℝ) / 2 - ε) ≤ L ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith
    have hAiL : Ai ≤ Real.sqrt (L5 X) := by
      rw [← hLdef, hAi, div_le_iff₀ hL0]
      have h2 : L ^ ((3 : ℝ) / 2) = Real.sqrt L * L := by
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one,
          Real.sqrt_eq_rpow]
      linarith
    have hmain := h61 X hX0 Ai hAi0 hAiL N₀ a
    rw [hJiA] at hmain
    have hmain2 : (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) =
        a % period (kOf κ X) ∧ ¬ GoodWindow d (δ / 2) Ji (2 ^ n))).card : ℝ) ≤
        Cp * Ji * Real.exp (-(c * L / Ai ^ 2)) * Ccl := by
      refine hmain.trans ?_
      apply mul_le_mul_of_nonneg_right _ hCcl0
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    refine hmain2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hCcl0
    have hexp : Real.exp (-(c * L / Ai ^ 2)) ≤ Real.exp (-(c * L ^ (2 * ε))) := by
      apply Real.exp_le_exp.2
      rw [neg_le_neg_iff]
      have e : c * L / Ai ^ 2 = c * (L ^ 3 / (Ji : ℝ) ^ 2) := by rw [hAi]; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [le_div_iff₀ (by positivity)]
      have hT2 : (Ji : ℝ) ^ 2 ≤ L ^ ((3 : ℝ) - 2 * ε) := by
        have h1 : (Ji : ℝ) ≤ L ^ ((3 : ℝ) / 2 - ε) := hJiT.trans hTle
        have h2 : (Ji : ℝ) ^ 2 ≤ (L ^ ((3 : ℝ) / 2 - ε)) ^ 2 := pow_le_pow_left₀ hJi_pos.le h1 2
        rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le] at h2
        convert h2 using 2; push_cast; ring
      have e2 : L ^ (2 * ε) * L ^ ((3 : ℝ) - 2 * ε) = L ^ 3 := by
        rw [← Real.rpow_add hL0]; norm_num
      calc L ^ (2 * ε) * (Ji : ℝ) ^ 2 ≤ L ^ (2 * ε) * L ^ ((3 : ℝ) - 2 * ε) :=
            mul_le_mul_of_nonneg_left hT2 (by positivity)
        _ = L ^ 3 := e2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hJiL hCp0) hexp (Real.exp_pos _).le (by positivity)
  -- good windows give a good bulk
  have hR1 : 1 ≤ R := by omega
  have hpos8 : 0 ≤ 8 * ((R : ℝ) * d + 1) / δ := by positivity
  have hTd : 2 * d ≤ T := by
    have : (2 * d : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hTδ : 8 * ((R : ℝ) * d + 1) / δ ≤ T := by linarith
  have hgoodbulk : ∀ n, (∀ i < R, GoodWindow d (δ / 2) (T / 2 ^ (i + 1)) (2 ^ n)) →
      GoodBulk d δ T (2 ^ n) := by
    intro n hg
    refine ⟨?_, fun w hw => ?_⟩
    · have h0 := (hg 0 (by omega)).1
      have : T - 1 ≤ 2 * (T / 2 ^ (0 + 1)) := by
        simp only [zero_add, pow_one]
        omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) this) h0
    · have hb := bulk_of_windows hd (by positivity : (0 : ℝ) ≤ δ / 2) hJd
        (fun i hi w hw => (hg i hi).2 w hw) w hw
      refine hb.trans ?_
      have hN : (T : ℝ) / 2 ≤ ((T - d + 1 : ℕ) : ℝ) := by
        have : T ≤ 2 * (T - d + 1) := by omega
        have : (T : ℝ) ≤ 2 * ((T - d + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hT0 : (0 : ℝ) < T := by linarith
      have hN0 : (0 : ℝ) < ((T - d + 1 : ℕ) : ℝ) := by linarith
      have h2R : (T : ℝ) / 2 ^ R ≤ T * δ / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : 8 ≤ δ * 2 ^ R := by rw [div_le_iff₀ hδ0] at hR8; linarith
        nlinarith
      have key : ((T : ℝ) / 2 ^ R + R * d + 1) / ((T - d + 1 : ℕ) : ℝ) ≤ δ / 2 := by
        rw [div_le_iff₀ hN0]
        have h1 : (R : ℝ) * d + 1 ≤ T * δ / 8 := by
          rw [div_le_iff₀ hδ0] at hTδ
          linarith
        nlinarith
      linarith
  -- the union over the windows
  have hsub : (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
      ¬ GoodBulk d δ T (2 ^ n)) ⊆ (range R).biUnion (fun i => (Ico N₀ (N₀ + X)).filter
        (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
          ¬ GoodWindow d (δ / 2) (T / 2 ^ (i + 1)) (2 ^ n))) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Finset.mem_biUnion]
    by_contra hnone
    push Not at hnone
    apply hn.2.2
    apply hgoodbulk n
    intro i hi
    have := hnone i (Finset.mem_range.2 hi)
    simp only [Finset.mem_filter, not_and, not_not] at this
    exact this hn.1 hn.2.1
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcr : (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
      ¬ GoodBulk d δ T (2 ^ n))).card : ℝ) ≤ ∑ i ∈ range R,
        (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
          ¬ GoodWindow d (δ / 2) (T / 2 ^ (i + 1)) (2 ^ n))).card : ℝ) := by
    exact_mod_cast hcard
  have hpe := pow_mul_exp_le hL1 hc hε0
  calc (((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
        ¬ GoodBulk d δ T (2 ^ n))).card : ℝ)
      ≤ ∑ _i ∈ range R, Cp * L ^ ((3 : ℝ) / 2) * Real.exp (-(c * L ^ (2 * ε))) * Ccl :=
        hcr.trans (Finset.sum_le_sum fun i hi => hwin i (Finset.mem_range.1 hi))
    _ = R * Cp * (L ^ ((3 : ℝ) / 2) * Real.exp (-(c * L ^ (2 * ε)))) * Ccl := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ R * Cp * ((2 / c) ^ k * k.factorial * Real.exp (-(c / 2 * L ^ (2 * ε)))) * Ccl := by
        apply mul_le_mul_of_nonneg_right _ hCcl0
        exact mul_le_mul_of_nonneg_left hpe (by positivity)
    _ = C' * Real.exp (-(c / 2 * L ^ (2 * ε))) * Ccl := by rw [hC']; ring

end ZeroFreePowers
