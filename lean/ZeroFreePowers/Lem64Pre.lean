import ZeroFreePowers.Lem64T

/-!
# Lemma 6.4, part F: the size condition on the prefactors

`pre_bound`: for `L` beyond an explicit threshold, `1 ≤ D ≤ 4√L/κ`, `r ≤ (C_b + 1) D²`,
`γ ≤ 2 L √L` and `s ≥ (1 - κ) L / 8`,
`(D/2) log(64 r² log(3·5^γ)) + K_b D³ log(D+2) + D log 2 ≤ (c_s/16) D² s log 5`.
-/

namespace ZeroFreePowers

lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.sqrt_eq_rpow]
  linarith

/-- The threshold for `pre_bound`. -/
noncomputable def preThreshold (κ Cb Kb cs : ℝ) : ℝ :=
  let c₉ := cs * (1 - κ) / 384
  let K₆ := 64 * (Cb + 1) ^ 2 * (256 / κ ^ 4) * 6
  let K₇ := 8 * max Kb 0 * Real.sqrt (6 / κ) / κ
  max (max 1 (Real.log 2 / c₉)) (max (|Real.log K₆| / c₉) (max ((7 / c₉) ^ 2) ((K₇ / c₉) ^ 4)))

set_option maxHeartbeats 1000000 in
/-- **The size condition.** -/
lemma pre_bound {κ Cb Kb cs L : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hCb : 0 < Cb) (hcs : 0 < cs)
    (hL : preThreshold κ Cb Kb cs ≤ L) {D r γ s : ℕ} (hD1 : 1 ≤ D)
    (hDL : (D : ℝ) ≤ 4 * Real.sqrt L / κ) (hr1 : 1 ≤ r) (hr : (r : ℝ) ≤ (Cb + 1) * D ^ 2)
    (hγ : (γ : ℝ) ≤ 2 * L * Real.sqrt L) (hs : (1 - κ) * L / 8 ≤ s) :
    (D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) +
      Kb * D ^ 3 * Real.log (D + 2) + D * Real.log 2 ≤ cs / 16 * (D : ℝ) ^ 2 * (s * Real.log 5) := by
  set c₉ := cs * (1 - κ) / 384 with hc₉
  set K₆ := 64 * (Cb + 1) ^ 2 * (256 / κ ^ 4) * 6 with hK₆
  set K₇ := 8 * max Kb 0 * Real.sqrt (6 / κ) / κ with hK₇
  have hκ' : 0 < 1 - κ := by linarith
  have hc₉0 : 0 < c₉ := by positivity
  have hK₆0 : 0 < K₆ := by positivity
  have hK₇0 : 0 ≤ K₇ := by positivity
  unfold preThreshold at hL
  simp only at hL
  rw [← hc₉, ← hK₆, ← hK₇] at hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hL
  have hL2 : Real.log 2 / c₉ ≤ L := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hL
  have hL6 : |Real.log K₆| / c₉ ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hL
  have hL7 : (7 / c₉) ^ 2 ≤ L :=
    le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))) hL
  have hL8 : (K₇ / c₉) ^ 4 ≤ L :=
    le_trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))) hL
  have hl5 := log_five_ge_one
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  set θ := (s : ℝ) * Real.log 5 with hθ
  have hθ : (1 - κ) * L / 8 ≤ θ := by
    have : (s : ℝ) ≤ s * Real.log 5 := le_mul_of_one_le_right (Nat.cast_nonneg s) hl5
    linarith
  -- each term is at most `(c_s/48) D² θ`
  have hc9θ : c₉ * L ≤ cs / 48 * θ := by
    rw [hc₉]
    have : cs / 48 * ((1 - κ) * L / 8) ≤ cs / 48 * θ := mul_le_mul_of_nonneg_left hθ (by positivity)
    linarith
  -- the third term
  have h3 : (D : ℝ) * Real.log 2 ≤ cs / 48 * (D : ℝ) ^ 2 * θ := by
    have h1 : Real.log 2 ≤ c₉ * L := by rw [div_le_iff₀ hc₉0] at hL2; linarith
    have hθ0 : 0 ≤ θ := by positivity
    calc (D : ℝ) * Real.log 2 ≤ D * (cs / 48 * θ) := mul_le_mul_of_nonneg_left (h1.trans hc9θ) (by positivity)
      _ ≤ D * (cs / 48 * θ) * D := le_mul_of_one_le_right (by positivity) hDr
      _ = cs / 48 * (D : ℝ) ^ 2 * θ := by ring
  -- the first term
  have h1 : (D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) ≤
      cs / 48 * (D : ℝ) ^ 2 * θ := by
    have hlog35 : Real.log (3 * 5 ^ γ) ≤ 6 * L * Real.sqrt L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h3' : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.add_one_le_exp (2 : ℝ)
        linarith
      have h5' : Real.log 5 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        nlinarith
      have hLs : 1 ≤ L * Real.sqrt L := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) γ]
    have hlog35pos : 0 < Real.log (3 * 5 ^ γ) := Real.log_pos (by
      have : (1 : ℝ) ≤ 5 ^ γ := one_le_pow₀ (by norm_num)
      linarith)
    have hbound : 64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ) ≤ K₆ * (L ^ 3 * Real.sqrt L) := by
      have hr2 : (r : ℝ) ^ 2 ≤ (Cb + 1) ^ 2 * (D : ℝ) ^ 4 := by
        calc (r : ℝ) ^ 2 ≤ ((Cb + 1) * D ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
          _ = (Cb + 1) ^ 2 * (D : ℝ) ^ 4 := by ring
      have hD4 : (D : ℝ) ^ 4 ≤ 256 / κ ^ 4 * L ^ 2 := by
        calc (D : ℝ) ^ 4 ≤ (4 * Real.sqrt L / κ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDL 4
          _ = 256 / κ ^ 4 * (Real.sqrt L * Real.sqrt L) ^ 2 := by field_simp; ring
          _ = 256 / κ ^ 4 * L ^ 2 := by rw [hsL]
      calc 64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)
          ≤ 64 * ((Cb + 1) ^ 2 * (256 / κ ^ 4 * L ^ 2)) * (6 * L * Real.sqrt L) := by
            gcongr
            exact hr2.trans (mul_le_mul_of_nonneg_left hD4 (by positivity))
        _ = K₆ * (L ^ 3 * Real.sqrt L) := by rw [hK₆]; ring
    have hpos : 0 < 64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ) := by positivity
    have hlog : Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) ≤ 2 * (c₉ * L) := by
      calc Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ))
          ≤ Real.log (K₆ * (L ^ 3 * Real.sqrt L)) := Real.log_le_log hpos hbound
        _ = Real.log K₆ + (3 * Real.log L + Real.log (Real.sqrt L)) := by
            have e1 : Real.log (K₆ * (L ^ 3 * Real.sqrt L)) =
                Real.log K₆ + Real.log (L ^ 3 * Real.sqrt L) := Real.log_mul hK₆0.ne' (by positivity)
            have e2 : Real.log (L ^ 3 * Real.sqrt L) = Real.log (L ^ 3) + Real.log (Real.sqrt L) :=
              Real.log_mul (by positivity) (by positivity)
            rw [e1, e2, Real.log_pow]
            push_cast
            ring
        _ ≤ |Real.log K₆| + (3 * (2 * Real.sqrt L) + Real.sqrt L) := by
            have e1 := log_le_two_sqrt (show 0 ≤ L by linarith)
            have e2 : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
              have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L by linarith)
              linarith
            have e3 := le_abs_self (Real.log K₆)
            linarith
        _ ≤ c₉ * L + c₉ * L := by
            have e1 : |Real.log K₆| ≤ c₉ * L := by rw [div_le_iff₀ hc₉0] at hL6; linarith
            have e2 : 7 * Real.sqrt L ≤ c₉ * L := by
              have h7 : 7 / c₉ ≤ Real.sqrt L := by
                rw [show 7 / c₉ = Real.sqrt ((7 / c₉) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
                exact Real.sqrt_le_sqrt hL7
              rw [div_le_iff₀ hc₉0] at h7
              calc 7 * Real.sqrt L ≤ (Real.sqrt L * c₉) * Real.sqrt L :=
                    mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg _)
                _ = c₉ * (Real.sqrt L * Real.sqrt L) := by ring
                _ = c₉ * L := by rw [hsL]
            linarith
        _ = 2 * (c₉ * L) := by ring
    have hθ0 : 0 ≤ θ := by positivity
    calc (D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ))
        ≤ (D : ℝ) / 2 * (2 * (c₉ * L)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = D * (c₉ * L) := by ring
      _ ≤ D * (cs / 48 * θ) := mul_le_mul_of_nonneg_left hc9θ (by positivity)
      _ ≤ D * (cs / 48 * θ) * D := le_mul_of_one_le_right (by positivity) hDr
      _ = cs / 48 * (D : ℝ) ^ 2 * θ := by ring
  -- the second term
  have h2 : Kb * D ^ 3 * Real.log (D + 2) ≤ cs / 48 * (D : ℝ) ^ 2 * θ := by
    have hlogD : 0 ≤ Real.log (D + 2) := Real.log_nonneg (by linarith)
    have hKb : Kb * D ^ 3 * Real.log (D + 2) ≤ max Kb 0 * D ^ 3 * Real.log (D + 2) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlogD
    refine hKb.trans ?_
    set y := Real.sqrt (Real.sqrt L) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hyy : y * y = Real.sqrt L := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hD2 : (D : ℝ) + 2 ≤ 6 / κ * (y * y) := by
      rw [hyy]
      have : 2 ≤ 2 * Real.sqrt L / κ := by
        rw [le_div_iff₀ hκ0]; nlinarith
      have e : 6 / κ * Real.sqrt L = 4 * Real.sqrt L / κ + 2 * Real.sqrt L / κ := by ring
      linarith
    have hlogD2 : Real.log (D + 2) ≤ 2 * (Real.sqrt (6 / κ) * y) := by
      refine (log_le_two_sqrt (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc Real.sqrt ((D : ℝ) + 2) ≤ Real.sqrt (6 / κ * (y * y)) := Real.sqrt_le_sqrt hD2
        _ = Real.sqrt (6 / κ) * y := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hy0]
    have hy8 : K₇ / c₉ ≤ y := by
      have h4 : (K₇ / c₉) ^ 4 ≤ y ^ 4 := by
        have : y ^ 4 = L := by
          calc y ^ 4 = (y * y) * (y * y) := by ring
            _ = L := by rw [hyy, hsL]
        rw [this]
        exact hL8
      exact le_of_pow_le_pow_left₀ (by norm_num) hy0 h4
    have hmain : max Kb 0 * D * Real.log (D + 2) ≤ c₉ * L := by
      calc max Kb 0 * D * Real.log (D + 2)
          ≤ max Kb 0 * (4 * Real.sqrt L / κ) * (2 * (Real.sqrt (6 / κ) * y)) := by
            gcongr
        _ = K₇ * (y * y) * y := by rw [hK₇, hyy]; field_simp; ring
        _ ≤ c₉ * y * (y * y) * y := by
            have : K₇ ≤ c₉ * y := by rw [div_le_iff₀ hc₉0] at hy8; linarith
            have hyy0 : 0 ≤ y * y := by positivity
            nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hyy0 hy0)]
        _ = c₉ * L := by
            have : y * (y * y) * y = L := by
              calc y * (y * y) * y = (y * y) * (y * y) := by ring
                _ = L := by rw [hyy, hsL]
            rw [mul_assoc, mul_assoc, ← mul_assoc y, this]
    have hθ0 : 0 ≤ θ := by positivity
    calc max Kb 0 * D ^ 3 * Real.log (D + 2) = (D : ℝ) ^ 2 * (max Kb 0 * D * Real.log (D + 2)) := by ring
      _ ≤ (D : ℝ) ^ 2 * (cs / 48 * θ) :=
          mul_le_mul_of_nonneg_left (hmain.trans hc9θ) (by positivity)
      _ = cs / 48 * (D : ℝ) ^ 2 * θ := by ring
  linarith

end ZeroFreePowers
