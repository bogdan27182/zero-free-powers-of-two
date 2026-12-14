import ZeroFreePowers.Lem64WinProps

/-!
# Lemma 6.4

`lemma_6_4`: Ford's bound (`FordBound`) and the inequality of Kerr, Mérai and Shparlinski
(`KMSBound`) imply the statement `Lemma64 κ` used throughout Section 6, for every `0 < κ < 1`.
-/

namespace ZeroFreePowers

open Finset

/-- `2^(P_k) = 1 + 5^k w'` with `5 ∤ w'`. -/
lemma two_pow_period_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ w', Nat.Coprime w' 5 ∧ 2 ^ period k = 1 + 5 ^ k * w' := by
  set w := 2 ^ period k - 1 with hwdef
  have hv : padicValNat 5 w = k := padicValNat_period_sub_one hk
  have h2 : 2 ≤ 2 ^ period k := by
    have := one_le_period k
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ period k := Nat.pow_le_pow_right (by norm_num) this
  have hw0 : w ≠ 0 := by omega
  have hdvd : 5 ^ k ∣ w := by rw [← hv]; exact pow_padicValNat_dvd
  refine ⟨w / 5 ^ k, ?_, ?_⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
    intro h
    have h1 : 5 ^ (k + 1) ∣ w := by
      rw [← Nat.mul_div_cancel' hdvd, pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    rw [← hv] at h1
    exact pow_succ_padicValNat_not_dvd hw0 h1
  · rw [Nat.mul_div_cancel' hdvd]
    omega

set_option maxHeartbeats 8000000 in
/-- **Lemma 6.4**, from Ford's bound and the inequality of Kerr, Mérai and Shparlinski. -/
theorem lemma_6_4 (hF : FordBound) (hK : KMSBound) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Lemma64 κ := by
  have hκ' : 0 < 1 - κ := by linarith
  set cs := κ ^ 2 * (1 - κ) / 8192 with hcs
  have hcs0 : 0 < cs := by positivity
  obtain ⟨Cb, Kb, hCb, D₀, hFord⟩ := hF (cs / 2) (by positivity)
  obtain ⟨c₆, hc₆⟩ : ∃ c : ℝ, c = cs * κ ^ 2 * (1 - κ) / (4096 * (Cb + 1) ^ 2) := ⟨_, rfl⟩
  have hc₆0 : 0 < c₆ := by rw [hc₆]; positivity
  set A₀ : ℝ := max (max 8 (128 / (1 - κ))) (4 * ((D₀ : ℝ) + 2)) with hA₀
  set Lm : ℝ := max (max (preThreshold κ Cb Kb cs) (2 / κ)) (max (8 / (1 - κ)) ((4 / κ ^ 2) ^ 2))
    with hLm
  refine ⟨A₀, c₆, 17, hc₆0, ⌈(5 : ℝ) ^ Lm⌉₊ + 1,
    fun X hX A hA hAL γ u M hγ1 hγ2 hu hM1 hM2 => ?_⟩
  -- the thresholds
  have hX5 : (5 : ℝ) ^ Lm ≤ X :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(5 : ℝ) ^ Lm⌉₊ ≤ X by omega))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hXge1 : 1 ≤ X := by omega
  have hLm' : Lm ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  set L := L5 X with hLdef
  have hLpre : preThreshold κ Cb Kb cs ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hLm'
  have hL2κ : 2 / κ ≤ L := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hLm'
  have hL8 : 8 / (1 - κ) ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hLm'
  have hLsq : (4 / κ ^ 2) ^ 2 ≤ L := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hLm'
  have hL1 : 8 ≤ L := by
    have : (8 : ℝ) ≤ 8 / (1 - κ) := by rw [le_div_iff₀ hκ']; nlinarith
    linarith
  have hA8 : 8 ≤ A := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hA
  have hA128 : 128 / (1 - κ) ≤ A := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hA
  have hAD : 4 * ((D₀ : ℝ) + 2) ≤ A := le_trans (le_max_right _ _) hA
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; linarith
  -- `k`
  set k := kOf κ X with hkdef
  have hkle : (k : ℝ) ≤ κ * L := Nat.floor_le (by positivity)
  have hkge : κ * L - 1 < k := Nat.sub_one_lt_floor _
  have hκL : 2 ≤ κ * L := by rw [div_le_iff₀ hκ0] at hL2κ; linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkL2 : κ * L / 2 ≤ k := by linarith
  -- `s`
  set s := ⌊(1 - κ) * L / 4⌋₊ with hsdef
  have hsle : (s : ℝ) ≤ (1 - κ) * L / 4 := Nat.floor_le (by positivity)
  have hsge : (1 - κ) * L / 4 - 1 < s := Nat.sub_one_lt_floor _
  have h1κL : 8 ≤ (1 - κ) * L := by rw [div_le_iff₀ hκ'] at hL8; linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hsL8 : (1 - κ) * L / 8 ≤ s := by linarith
  -- `J` and `γ`
  set J := JOf A X with hJdef
  have hJle : (J : ℝ) ≤ A * L := Nat.floor_le (by positivity)
  have hJge : A * L - 1 < J := Nat.sub_one_lt_floor _
  have hAL2 : 8 ≤ A * L := by nlinarith
  have hγlo : A * L / 4 ≤ γ := by linarith
  have hγhi : (γ : ℝ) ≤ 2 * A * L := by
    have : (γ : ℝ) ≤ 2 * J := by exact_mod_cast hγ2
    linarith
  have hγL : (γ : ℝ) ≤ 2 * L * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left hAL (show (0 : ℝ) ≤ 2 * L by positivity)
    nlinarith
  have hγ1' : 1 ≤ γ := by
    have : (1 : ℝ) ≤ γ := by linarith
    exact_mod_cast this
  -- `D`
  set D := γ / k with hDdef
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  have hDle : (D : ℝ) ≤ γ / k := Nat.cast_div_le
  have hDge : (γ : ℝ) / k - 1 < D := by
    have h := Nat.lt_mul_div_succ γ hk1
    have h' : (γ : ℝ) < k * (D + 1) := by exact_mod_cast h
    rw [div_sub_one hkr.ne', div_lt_iff₀ hkr]
    linarith
  have hDA : (D : ℝ) ≤ 4 * A / κ := by
    refine hDle.trans ?_
    rw [div_le_div_iff₀ hkr hκ0]
    nlinarith
  have hDsq : (D : ℝ) ≤ 4 * Real.sqrt L / κ :=
    hDA.trans (div_le_div_of_nonneg_right (by linarith) hκ0.le)
  have hDlo : A / 4 - 1 < D := by
    have : A / 4 ≤ (γ : ℝ) / k := by
      rw [le_div_iff₀ hkr]
      have : A / 4 * k ≤ A / 4 * (κ * L) := mul_le_mul_of_nonneg_left hkle (by positivity)
      nlinarith
    linarith
  have hD0 : D₀ ≤ D := by
    have : (D₀ : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hdom : (D : ℝ) / 4 + 1 ≤ k := by
    have h1 : 4 / κ ^ 2 ≤ Real.sqrt L := by
      rw [show 4 / κ ^ 2 = Real.sqrt ((4 / κ ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hLsq
    have h2 : 2 * Real.sqrt L / κ ≤ κ * L / 2 := by
      rw [div_le_div_iff₀ hκ0 (by norm_num)]
      have : 4 ≤ κ ^ 2 * Real.sqrt L := by rw [div_le_iff₀ (by positivity)] at h1; linarith
      nlinarith
    have h3 : Real.sqrt L / κ + 1 ≤ 2 * Real.sqrt L / κ := by
      have : 1 ≤ Real.sqrt L / κ := by rw [le_div_iff₀ hκ0]; linarith
      have e : 2 * Real.sqrt L / κ = Real.sqrt L / κ + Real.sqrt L / κ := by ring
      linarith
    have h4 : (D : ℝ) / 4 ≤ Real.sqrt L / κ := by
      have := hDsq
      have e : 4 * Real.sqrt L / κ / 4 = Real.sqrt L / κ := by ring
      linarith [div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 4 by norm_num)]
    linarith
  -- `r`
  set r := ⌈Cb * (D : ℝ) ^ 2⌉₊ with hrdef
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hrle : (r : ℝ) ≤ (Cb + 1) * D ^ 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Cb * D ^ 2 by positivity)
    have : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- the window
  obtain ⟨hWsub, hWv, hWlo, hWcard⟩ := window_props hk1 hs1 rfl hdom hγ1'
  have hWsum : cs * (D : ℝ) ^ 2 ≤ ∑ t ∈ window k s γ, (t : ℝ) := by
    have hks : (k : ℝ) + s ≤ L := by linarith
    have hks0 : (0 : ℝ) < k + s := by linarith
    have hcard : A * (1 - κ) / 128 ≤ (window k s γ).card := by
      have h1 : A * (1 - κ) / 64 ≤ (γ : ℝ) * (s / 2) / ((k + s / 2) * (k + s)) := by
        rw [le_div_iff₀ (by positivity)]
        have hprod : ((k : ℝ) + s / 2) * (k + s) ≤ L * L := by
          have : (k : ℝ) + s / 2 ≤ L := by linarith
          exact mul_le_mul this hks (by positivity) (by linarith)
        have hγs : A * L / 4 * ((1 - κ) * L / 16) ≤ (γ : ℝ) * (s / 2) := by
          apply mul_le_mul hγlo (by linarith) (by positivity) (by positivity)
        calc A * (1 - κ) / 64 * (((k : ℝ) + s / 2) * (k + s)) ≤ A * (1 - κ) / 64 * (L * L) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = A * L / 4 * ((1 - κ) * L / 16) := by ring
          _ ≤ (γ : ℝ) * (s / 2) := hγs
      have h2 : A * (1 - κ) / 128 ≤ A * (1 - κ) / 64 - 1 := by
        rw [div_le_iff₀ hκ'] at hA128
        nlinarith
      linarith
    have hlo : A / 4 ≤ (γ : ℝ) / (k + s) := by
      rw [le_div_iff₀ hks0]
      nlinarith
    have hsum := Finset.card_nsmul_le_sum (window k s γ) (fun t => (t : ℝ)) (A / 4)
      (fun t ht => hlo.trans (hWlo t ht))
    rw [nsmul_eq_mul] at hsum
    have hD2 : (D : ℝ) ^ 2 ≤ 16 * A ^ 2 / κ ^ 2 := by
      calc (D : ℝ) ^ 2 ≤ (4 * A / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hDA 2
        _ = 16 * A ^ 2 / κ ^ 2 := by ring
    calc cs * (D : ℝ) ^ 2 ≤ cs * (16 * A ^ 2 / κ ^ 2) := mul_le_mul_of_nonneg_left hD2 hcs0.le
      _ = A * (1 - κ) / 128 * (A / 4) := by rw [hcs]; field_simp; ring
      _ ≤ (window k s γ).card * (A / 4) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := hsum
  -- the remaining factors and Ford
  have hpre := pre_bound hκ0 hκ1 hCb hcs0 hLpre hD1 hDsq hr1 hrle hγL hsL8
  have hford := hFord D hD0 (5 ^ s) (Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨w', hw', hg⟩ := two_pow_period_eq hk1
  -- the exponent
  have hexpo : Real.exp (-(cs * (D : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) * (s * Real.log 5))) ≤
      Real.exp (-(c₆ * L / A ^ 2)) := by
    apply Real.exp_le_exp.2
    have hl5 := log_five_ge_one
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hR : (r : ℝ) ^ 2 ≤ (Cb + 1) ^ 2 * (D : ℝ) ^ 4 := by
      calc (r : ℝ) ^ 2 ≤ ((Cb + 1) * D ^ 2) ^ 2 := pow_le_pow_left₀ hr0.le hrle 2
        _ = (Cb + 1) ^ 2 * (D : ℝ) ^ 4 := by ring
    have hD2 : (D : ℝ) ^ 2 * κ ^ 2 ≤ 16 * A ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hDA 2
      rw [div_pow] at this
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have hslog : (1 - κ) * L / 8 ≤ s * Real.log 5 := by
      have : (s : ℝ) ≤ s * Real.log 5 := le_mul_of_one_le_right (Nat.cast_nonneg s) hl5
      linarith
    rw [neg_le_neg_iff]
    have hA0 : (0 : ℝ) < A ^ 2 := by positivity
    suffices key : c₆ * L * (32 * (r : ℝ) ^ 2) ≤ cs * (D : ℝ) ^ 2 * (s * Real.log 5) * A ^ 2 by
      calc c₆ * L / A ^ 2 = c₆ * L * (32 * (r : ℝ) ^ 2) / (32 * (r : ℝ) ^ 2 * A ^ 2) := by
            field_simp
        _ ≤ cs * (D : ℝ) ^ 2 * (s * Real.log 5) * A ^ 2 / (32 * (r : ℝ) ^ 2 * A ^ 2) :=
            div_le_div_of_nonneg_right key (by positivity)
        _ = cs * (D : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) * (s * Real.log 5) := by field_simp
    calc c₆ * L * (32 * (r : ℝ) ^ 2) ≤ c₆ * L * (32 * ((Cb + 1) ^ 2 * (D : ℝ) ^ 4)) := by
          gcongr
      _ = cs * (1 - κ) * L / 128 * ((D : ℝ) ^ 2 * κ ^ 2) * (D : ℝ) ^ 2 := by
          rw [hc₆]; field_simp; ring
      _ ≤ cs * (1 - κ) * L / 128 * (16 * A ^ 2) * (D : ℝ) ^ 2 := by gcongr
      _ = cs * (D : ℝ) ^ 2 * ((1 - κ) * L / 8) * A ^ 2 := by ring
      _ ≤ cs * (D : ℝ) ^ 2 * (s * Real.log 5) * A ^ 2 := by gcongr
  -- the double sums
  set P := 5 ^ s with hP
  have hsquare : ∀ u' : ℕ, Nat.Coprime u' 5 →
      ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, ex (((u' * (1 + 5 ^ k * w') ^ (x * y) : ℕ) : ℝ) / 5 ^ γ)‖ ≤
        (P : ℝ) ^ 2 * Real.exp (-(c₆ * L / A ^ 2)) := by
    intro u' hu'
    have h := T_bound hK hk1 hw' rfl hD1 hr1 hcs0 hford (window k s γ) hWsub hWv hWsum hpre u' hu'
    have hP0 : (0 : ℝ) < (P : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hP0] at h
    calc _ ≤ Real.exp (-(cs * (D : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) * (s * Real.log 5))) * (P : ℝ) ^ 2 := h
      _ ≤ Real.exp (-(c₆ * L / A ^ 2)) * (P : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hexpo hP0.le
      _ = _ := by ring
  set f : ℕ → ℂ := fun n => ex (((u * (2 ^ period k) ^ n : ℕ) : ℝ) / 5 ^ γ) with hf
  have hT : ∀ h, ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P, f (h + x * y)‖ ≤
      (P : ℝ) ^ 2 * Real.exp (-(c₆ * L / A ^ 2)) := by
    intro h
    have hcop : Nat.Coprime (u * (2 ^ period k) ^ h) 5 :=
      Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hu).symm (Nat.Coprime.pow_left h
        (Nat.Coprime.pow_left (period k) (by norm_num : Nat.Coprime 2 5)))
    have e : ∀ x y : ℕ, f (h + x * y) =
        ex ((((u * (2 ^ period k) ^ h) * (1 + 5 ^ k * w') ^ (x * y) : ℕ) : ℝ) / 5 ^ γ) := by
      intro x y
      have hnat : u * (2 ^ period k) ^ (h + x * y) =
          (u * (2 ^ period k) ^ h) * (1 + 5 ^ k * w') ^ (x * y) := by
        rw [pow_add, ← hg]; ring
      show ex (((u * (2 ^ period k) ^ (h + x * y) : ℕ) : ℝ) / 5 ^ γ) = _
      rw [hnat]
    simp_rw [e]
    exact hsquare _ hcop
  have hsa := shift_average f (fun n => (norm_ex _).le) M P (Nat.one_le_pow _ _ (by norm_num)) hT
  -- the boundary term
  set e := Real.exp (-(c₆ * L / A ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hPe : (P : ℝ) ^ 2 * e / (P : ℝ) ^ 2 = e := mul_div_cancel_left₀ e (by positivity)
  rw [mul_div_assoc, hPe] at hsa
  have hbdry : 2 * (P : ℝ) ^ 2 ≤ 16 * e * M := by
    have hP2 : (P : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 - κ) / 2) := by
      have h1 : (P : ℝ) ^ 2 = (5 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, hP]; push_cast; ring
      rw [h1, ← five_rpow_L5 hXge1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      rw [← hLdef]
      linarith
    have hPk : (period k : ℝ) ≤ 4 * (X : ℝ) ^ κ := period_le_rpow hκ0 hXge1
    have hXe : (X : ℝ) ^ (-((1 - κ) / 2)) ≤ e := by
      apply rpow_neg_le_exp hXge1 hc₆0.le (by linarith)
      have hA1 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
      have hc₆le : c₆ ≤ (1 - κ) / 2 := by
        rw [hc₆, hcs, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : κ ^ 2 ≤ 1 := by nlinarith
        have h1' : κ ^ 2 * (1 - κ) ≤ 1 := by nlinarith
        have h3 : (1 : ℝ) ≤ (Cb + 1) ^ 2 := by nlinarith
        have h4 : κ ^ 2 * (1 - κ) / 8192 * κ ^ 2 * (1 - κ) * 2 ≤ (1 - κ) * 1 := by
          have h6 : κ ^ 2 * (1 - κ) / 8192 * κ ^ 2 * 2 ≤ 1 := by nlinarith
          nlinarith
        have h5 : (1 - κ) * 1 ≤ (1 - κ) * (4096 * (Cb + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hκ'.le
        linarith
      calc c₆ / A ^ 2 ≤ c₆ / 1 := div_le_div_of_nonneg_left hc₆0.le (by norm_num) hA1
        _ ≤ (1 - κ) / 2 := by rw [div_one]; exact hc₆le
    have hXsplit : (X : ℝ) = (X : ℝ) ^ (1 - κ) * (X : ℝ) ^ κ := by
      rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
    have hXhalf : (X : ℝ) ^ (-((1 - κ) / 2)) * (X : ℝ) ^ (1 - κ) = (X : ℝ) ^ ((1 - κ) / 2) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    have hXκ : 0 < (X : ℝ) ^ κ := by positivity
    have hM : (X : ℝ) ^ (1 - κ) / 8 ≤ M := by
      have hPk0 : (0 : ℝ) < period k := by exact_mod_cast (show 0 < period k by
        have := one_le_period k; omega)
      have h1 : (X : ℝ) / (2 * period k) ≥ (X : ℝ) / (8 * (X : ℝ) ^ κ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
      have h2 : (X : ℝ) / (8 * (X : ℝ) ^ κ) = (X : ℝ) ^ (1 - κ) / 8 := by
        rw [Real.rpow_sub hXpos, Real.rpow_one]
        field_simp
      linarith
    have hXh0 : 0 ≤ (X : ℝ) ^ (-((1 - κ) / 2)) := by positivity
    calc 2 * (P : ℝ) ^ 2 ≤ 2 * (X : ℝ) ^ ((1 - κ) / 2) := by linarith
      _ = 16 * ((X : ℝ) ^ (-((1 - κ) / 2)) * ((X : ℝ) ^ (1 - κ) / 8)) := by rw [← hXhalf]; ring
      _ ≤ 16 * (e * M) := by gcongr
      _ = 16 * e * M := by ring
  calc ‖∑ h ∈ range M, ex (((u * (2 ^ period k) ^ h : ℕ) : ℝ) / 5 ^ γ)‖
      = ‖∑ h ∈ range M, f h‖ := rfl
    _ ≤ 2 * (P : ℝ) ^ 2 + M * e := hsa
    _ ≤ 16 * e * M + M * e := by linarith
    _ = 17 * Real.exp (-(c₆ * L5 X / A ^ 2)) * M := by rw [he, hLdef]; ring

end ZeroFreePowers
