import ZeroFreePowers.Lem64Window

/-!
# Lemma 6.4, part E: the double sum on one square

`T_bound`: from `KMSBound`, a Ford bound at degree `D = ⌊γ/k⌋` with `r = ⌈C_b D²⌉`, a window `W`
of degrees with the right denominators and `∑_{t ∈ W} t ≥ c_s D²`, and the size condition `hpre`
on the remaining factors,
`‖∑_{x,y ≤ P} e(u (1 + w)^(xy) / 5^γ)‖ / P² ≤ exp(-(c_s D² / (32 r²)) log P)`.
-/

namespace ZeroFreePowers

open Finset

lemma le_exp_div_of_pow_le {x a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : x ^ n ≤ Real.exp a) : x ≤ Real.exp (a / n) := by
  by_contra hc
  push Not at hc
  have h1 : Real.exp (a / n) ^ n < x ^ n := pow_lt_pow_left₀ hc (Real.exp_pos _).le (by omega)
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))] at h1
  linarith

/-- **The double sum on one square.** -/
lemma T_bound (hKMS : KMSBound) {k w' γ s D r : ℕ} (hk : 1 ≤ k) (hw' : Nat.Coprime w' 5)
    (hD : D = γ / k) (hD1 : 1 ≤ D) (hr1 : 1 ≤ r) {Kb cs : ℝ} (hcs : 0 < cs)
    (hford : (vinoCount r D (5 ^ s) : ℝ) ≤
      Real.exp (Kb * D ^ 3 * Real.log (D + 2)) *
        ((5 ^ s : ℕ) : ℝ) ^ (2 * (r : ℝ) - D * (D + 1) / 2 + cs / 2 * D ^ 2 / 4))
    (W : Finset ℕ) (hW : W ⊆ Icc 1 D)
    (hWv : ∀ t ∈ W, k * t - e5 t < γ ∧ s * t ≤ 2 * (γ - (k * t - e5 t)) ∧
      2 * (γ - (k * t - e5 t)) ≤ 3 * (s * t) ∧
      ∀ j, t < j → j < D + 1 → k * t - e5 t + 1 ≤ k * j - e5 j)
    (hWsum : cs * (D : ℝ) ^ 2 ≤ ∑ t ∈ W, (t : ℝ))
    (hpre : (D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) +
      Kb * D ^ 3 * Real.log (D + 2) + D * Real.log 2 ≤ cs / 16 * (D : ℝ) ^ 2 * (s * Real.log 5))
    (u : ℕ) (hu : Nat.Coprime u 5) :
    ‖∑ x ∈ Icc 1 (5 ^ s), ∑ y ∈ Icc 1 (5 ^ s),
        ex (((u * (1 + 5 ^ k * w') ^ (x * y) : ℕ) : ℝ) / 5 ^ γ)‖ / ((5 ^ s : ℕ) : ℝ) ^ 2 ≤
      Real.exp (-(cs * (D : ℝ) ^ 2 / (32 * (r : ℝ) ^ 2) * (s * Real.log 5))) := by
  set θ := (s : ℝ) * Real.log 5 with hθ
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hγ : γ ≤ k * (D + 1) := by
    rw [hD]
    exact (Nat.lt_mul_div_succ γ (show 0 < k by omega)).le
  rw [double_sum_poly hk hγ (by omega), Nat.add_sub_cancel]
  set a : ℕ → ℕ := fun t => qnum γ (bt k w' u γ (D + 1) t) with ha
  set q : ℕ → ℕ := fun t => qden γ (bt k w' u γ (D + 1) t) with hq
  have hcop : ∀ t ∈ Icc 1 D, 1 ≤ q t ∧ Nat.Coprime (a t) (q t) :=
    fun t _ => ⟨qden_pos _ _, qnum_coprime _ _⟩
  have hkms := hKMS (5 ^ s) r D (Nat.one_le_pow _ _ (by norm_num)) hr1 hD1 a q hcop
  set x := ‖∑ x ∈ Icc 1 (5 ^ s), ∑ y ∈ Icc 1 (5 ^ s),
    ex (∑ t ∈ Icc 1 D, (a t : ℝ) / q t * ((x * y : ℕ) : ℝ) ^ t)‖ / ((5 ^ s : ℕ) : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  -- the logarithmic factor
  set Qm := (Icc 1 D).sup q with hQm
  have hQm1 : 1 ≤ Qm := le_trans (hcop 1 (Finset.mem_Icc.2 ⟨le_rfl, hD1⟩)).1
    (Finset.le_sup (f := q) (Finset.mem_Icc.2 ⟨le_rfl, hD1⟩))
  have hQm5 : Qm ≤ 5 ^ γ := Finset.sup_le (fun t _ => qden_le _ _)
  have hlog3 : 0 < Real.log (3 * (Qm : ℝ)) := Real.log_pos (by
    have : (1 : ℝ) ≤ Qm := by exact_mod_cast hQm1
    linarith)
  have hF : (64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ))) ^ ((D : ℝ) / 2) ≤
      Real.exp ((D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ))) := by
    have hbase : 64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ)) ≤ 64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by positivity)
      have : (Qm : ℝ) ≤ 5 ^ γ := by exact_mod_cast hQm5
      linarith
    have hpos : 0 < 64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ)) := by positivity
    calc (64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ))) ^ ((D : ℝ) / 2)
        ≤ (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) ^ ((D : ℝ) / 2) :=
          Real.rpow_le_rpow hpos.le hbase (by positivity)
      _ = Real.exp ((D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ))) := by
          rw [Real.rpow_def_of_pos (lt_of_lt_of_le hpos hbase)]
          ring_nf
  -- the product of the factors
  have hPi : ∏ t ∈ Icc 1 D, min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) +
      ((5 ^ s : ℕ) : ℝ) ^ (-(t : ℝ)) * (q t : ℝ) ^ (1 / 2 : ℝ)) ≤
      Real.exp (D * Real.log 2 - θ * (cs * (D : ℝ) ^ 2 / 4)) := by
    have h1 := prod_window_le (D := D) (fun t => min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) +
      ((5 ^ s : ℕ) : ℝ) ^ (-(t : ℝ)) * (q t : ℝ) ^ (1 / 2 : ℝ)))
      (fun t => kms_factor_nonneg _ _ _) (fun t => min_le_left _ _) (θ := θ) W hW (by
        intro t ht
        obtain ⟨hv, hlo, hhi, hdom⟩ := hWv t ht
        have htD : t < D + 1 := by have := Finset.mem_Icc.1 (hW ht); omega
        obtain ⟨a', ha', hbv⟩ := b_val (u := u) (γ := γ) hw' hu htD hv hdom
        have hqt : q t = 5 ^ (γ - (k * t - e5 t)) := qden_eq hv ha' hbv
        show min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) + ((5 ^ s : ℕ) : ℝ) ^ (-(t : ℝ)) *
          (q t : ℝ) ^ (1 / 2 : ℝ)) ≤ 2 * Real.exp (-((t : ℝ) / 4 * θ))
        rw [hqt]
        exact factor_window hlo hhi)
    refine h1.trans ?_
    have hcard : (W.card : ℝ) ≤ D := by
      have := Finset.card_le_card hW
      rw [Nat.card_Icc] at this
      exact_mod_cast (show W.card ≤ D by omega)
    have h2 : (2 : ℝ) ^ W.card ≤ Real.exp (D * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by norm_num)))
    have h3 : Real.exp (-(θ * ∑ t ∈ W, (t : ℝ) / 4)) ≤ Real.exp (-(θ * (cs * (D : ℝ) ^ 2 / 4))) := by
      apply Real.exp_le_exp.2
      have hθ0 : 0 ≤ θ := by positivity
      have : cs * (D : ℝ) ^ 2 / 4 ≤ ∑ t ∈ W, (t : ℝ) / 4 := by
        rw [← Finset.sum_div]
        linarith
      nlinarith
    calc (2 : ℝ) ^ W.card * Real.exp (-(θ * ∑ t ∈ W, (t : ℝ) / 4))
        ≤ Real.exp (D * Real.log 2) * Real.exp (-(θ * (cs * (D : ℝ) ^ 2 / 4))) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (D * Real.log 2 - θ * (cs * (D : ℝ) ^ 2 / 4)) := by
          rw [← Real.exp_add]; ring_nf
  -- combine
  have hP1 : ((5 ^ s : ℕ) : ℝ) ^ (2 * (r : ℝ) - D * (D + 1) / 2 + cs / 2 * D ^ 2 / 4) *
      ((5 ^ s : ℕ) : ℝ) ^ (-(2 * r : ℝ) + D * (D + 1) / 2) = Real.exp (θ * (cs * D ^ 2 / 8)) := by
    rw [five_pow_rpow, five_pow_rpow, ← Real.exp_add]
    congr 1
    rw [hθ]
    ring
  have hN0 : (0 : ℝ) ≤ vinoCount r D (5 ^ s) := Nat.cast_nonneg _
  have hbig : x ^ (2 * r ^ 2) ≤ Real.exp (-(θ * (cs * (D : ℝ) ^ 2 / 16))) := by
    refine hkms.trans ?_
    have hF0 : 0 ≤ (64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ))) ^ ((D : ℝ) / 2) := by positivity
    have hP2 : 0 ≤ ((5 ^ s : ℕ) : ℝ) ^ (-(2 * r : ℝ) + D * (D + 1) / 2) := by positivity
    have hPi0 : 0 ≤ ∏ t ∈ Icc 1 D, min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((5 ^ s : ℕ) : ℝ) ^ (-(t : ℝ)) * (q t : ℝ) ^ (1 / 2 : ℝ)) :=
      Finset.prod_nonneg (fun t _ => kms_factor_nonneg _ _ _)
    calc (64 * (r : ℝ) ^ 2 * Real.log (3 * (Qm : ℝ))) ^ ((D : ℝ) / 2) * (vinoCount r D (5 ^ s) : ℝ) *
          ((5 ^ s : ℕ) : ℝ) ^ (-(2 * r : ℝ) + D * (D + 1) / 2) *
          ∏ t ∈ Icc 1 D, min 1 ((q t : ℝ) ^ (-(1 / 2 : ℝ)) +
            ((5 ^ s : ℕ) : ℝ) ^ (-(t : ℝ)) * (q t : ℝ) ^ (1 / 2 : ℝ))
        ≤ Real.exp ((D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ))) *
            (Real.exp (Kb * D ^ 3 * Real.log (D + 2)) *
              ((5 ^ s : ℕ) : ℝ) ^ (2 * (r : ℝ) - D * (D + 1) / 2 + cs / 2 * D ^ 2 / 4)) *
            ((5 ^ s : ℕ) : ℝ) ^ (-(2 * r : ℝ) + D * (D + 1) / 2) *
            Real.exp (D * Real.log 2 - θ * (cs * (D : ℝ) ^ 2 / 4)) := by
          gcongr
      _ = Real.exp ((D : ℝ) / 2 * Real.log (64 * (r : ℝ) ^ 2 * Real.log (3 * 5 ^ γ)) +
            Kb * D ^ 3 * Real.log (D + 2) + θ * (cs * D ^ 2 / 8) +
            (D * Real.log 2 - θ * (cs * (D : ℝ) ^ 2 / 4))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, ← hP1]
          ring
      _ ≤ Real.exp (-(θ * (cs * (D : ℝ) ^ 2 / 16))) := by
          apply Real.exp_le_exp.2
          rw [hθ] at *
          nlinarith
  have hfin := le_exp_div_of_pow_le (by nlinarith : 1 ≤ 2 * r ^ 2) hbig
  refine hfin.trans (le_of_eq ?_)
  congr 1
  push_cast
  field_simp
  ring

end ZeroFreePowers
