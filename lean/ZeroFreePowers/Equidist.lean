import ZeroFreePowers.Weyl

/-!
# Polynomial exponents reach every short mantissa interval (conditional on Baker–Wüstholz)

`BakerBound` is the consequence of the Baker–Wüstholz lower bound for two logarithms used in the
paper: `‖m log₁₀ 2‖ ≥ c m^{-μ}` for all integers `m ≥ 1`, with fixed `c > 0`, `μ ≥ 1`. It is not
in Mathlib.

`exists_mantissa_poly`: assuming it, for each degree `d ≥ 1` there are `σ, δ > 0` such that for
all large `T`, every `Q ≤ T^σ`, every `a₀, r` and every interval of length `ℓ ≥ T^{-δ}`, some
`t < T` puts `θ (4 (a₀ + Q t)^d + r)` into the interval modulo one (`θ = log₁₀ 2`). The proof
combines Weyl differencing (`weyl_bound`), the hypothesis, and the Fejér existence lemma.
-/

namespace ZeroFreePowers

open Finset Filter Topology

/-- The Baker–Wüstholz bound for `θ = log₁₀ 2`, in the form used in the paper. -/
def BakerBound : Prop :=
  ∃ c μ : ℝ, 0 < c ∧ 1 ≤ μ ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ (-μ) ≤ dZ (m * Real.logb 10 2)

lemma polyLead_add_const {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {f : ℕ → ℝ} (h : PolyLead k α f)
    (c : ℝ) : PolyLead k α (fun t => f t + c) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro b
  convert h b using 1
  funext t
  ring

/-- The phase `m θ (4 (a₀ + Q t)^d + r)` has degree `d` and leading coefficient `4 m θ Q^d`. -/
lemma polyLead_phase {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (a₀ Q r : ℕ) :
    PolyLead d (4 * m * Real.logb 10 2 * (Q : ℝ) ^ d)
      (fun t => (m : ℝ) * (Real.logb 10 2 * (4 * ((a₀ + Q * t : ℕ) : ℝ) ^ d + r))) := by
  have h := polyLead_add_const hd (polyLead_pow d (4 * m * Real.logb 10 2) a₀ Q)
    ((m : ℝ) * Real.logb 10 2 * r)
  convert h using 1
  funext t
  push_cast
  ring

lemma eventually_lt_of_rpow_neg {K ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∀ᶠ T in atTop, K * T ^ (-ε) < b ∨ b ≤ 0 := by
  by_cases hb : b ≤ 0
  · exact Eventually.of_forall fun _ => Or.inr hb
  push Not at hb
  have h := (tendsto_rpow_neg_atTop hε).const_mul K
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hb)).mono fun T hT => Or.inl hT

set_option maxHeartbeats 4000000 in
/-- **Mantissas along a polynomial phase**, assuming `BakerBound`: if every multiple `m x_t`
has degree `d` and leading coefficient `4 L m θ Q^d` (`L ≥ 1` an integer), then `x_t`, `t < T`,
meets every interval of length `ℓ ≥ T^{-δ}` modulo one. -/
theorem exists_mantissa_gen (hB : BakerBound) {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (hL : 1 ≤ L) :
    ∃ σ δ : ℝ, 0 < σ ∧ 0 < δ ∧ ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ (T : ℝ) ^ σ → ∀ x : ℕ → ℝ,
      (∀ m : ℕ, PolyLead d (4 * L * m * Real.logb 10 2 * (Q : ℝ) ^ d) (fun t => m * x t)) →
      ∀ c ℓ : ℝ, (T : ℝ) ^ (-δ) ≤ ℓ → ℓ ≤ 1 → ∃ t < T, dZ (x t - c) < ℓ / 2 := by
  obtain ⟨cB, μ, hcB, hμ, hBak⟩ := hB
  obtain ⟨Cw, hCw1, hCw⟩ := weyl_bound d hd
  set τ : ℝ := 1 / (4 * d * μ) with hτ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hτle : τ ≤ 1 / 4 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set w := wexp d with hw
  have hw0 : 0 < w := wexp_pos d
  have hw1 : w ≤ 1 := wexp_le_one d
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set K1 : ℝ := 3 + cB⁻¹ * (4 * L * d.factorial) ^ μ with hK1
  have hK1pos : 0 < K1 := by rw [hK1]; positivity
  set δ : ℝ := τ * w / 8 with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  refine ⟨τ, δ, hτpos, hδpos, ?_⟩
  -- the thresholds for large `T`
  have ev1 := eventually_lt_of_rpow_neg (K := 3 * (Cw * K1) ^ w) (ε := 3 * τ * w / 4)
    (by positivity) (1 / 2)
  have ev2 := eventually_lt_of_rpow_neg (K := 3) (ε := τ - τ * w / 4)
    (by nlinarith) 1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨max T₁ 1, fun T hT Q hQ1 hQT x hx c ℓ hℓ hℓ1 => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : (0 : ℝ) < T := by linarith
  obtain ⟨h1, h2⟩ := hT₁ T (le_trans (le_max_left _ _) hT)
  have h1 : 3 * (Cw * K1) ^ w * (T : ℝ) ^ (-(3 * τ * w / 4)) < 1 / 2 := by
    rcases h1 with h | h
    · exact h
    · norm_num at h
  have h2 : 3 * (T : ℝ) ^ (-(τ - τ * w / 4)) < 1 := by
    rcases h2 with h | h
    · exact h
    · norm_num at h
  set θ := Real.logb 10 2 with hθ
  -- parameters
  have hTτ : (1 : ℝ) ≤ (T : ℝ) ^ τ := Real.one_le_rpow hT1 hτpos.le
  set H : ℕ := ⌊(T : ℝ) ^ τ⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by simpa using hTτ)
  have hHle : (H : ℝ) ≤ (T : ℝ) ^ τ := Nat.floor_le (by positivity)
  have hHge : (T : ℝ) ^ τ / 2 ≤ H := by
    have := Nat.lt_floor_add_one ((T : ℝ) ^ τ)
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    linarith
  set R : ℕ := ⌈2 / ℓ ^ 2⌉₊ with hR
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hR2 : 2 / ℓ ^ 2 ≤ R := Nat.le_ceil _
  -- `2/ℓ² ≤ 2 T^{2δ}` and `R ≤ 3 T^{τ w / 4}`
  have hℓ2 : 2 / ℓ ^ 2 ≤ 2 * (T : ℝ) ^ (τ * w / 4) := by
    have : (T : ℝ) ^ (-(τ * w / 4)) ≤ ℓ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hℓ 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      calc (T : ℝ) ^ (-(τ * w / 4)) = (T : ℝ) ^ (-δ * (2 : ℕ)) := by rw [hδ]; push_cast; ring_nf
        _ ≤ ℓ ^ 2 := this
    rw [div_le_iff₀ (by positivity)]
    have hpow : (T : ℝ) ^ (τ * w / 4) * (T : ℝ) ^ (-(τ * w / 4)) = 1 := by
      rw [← Real.rpow_add hTpos]; simp
    nlinarith [Real.rpow_nonneg hTpos.le (τ * w / 4)]
  have hRle : (R : ℝ) ≤ 3 * (T : ℝ) ^ (τ * w / 4) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 / ℓ ^ 2 by positivity)
    have h1' : (1 : ℝ) ≤ (T : ℝ) ^ (τ * w / 4) := Real.one_le_rpow hT1 (by positivity)
    rw [← hR] at this
    linarith
  -- `R ≤ T^τ`
  have hRτ : (R : ℝ) ≤ (T : ℝ) ^ τ := by
    have e : 3 * (T : ℝ) ^ (τ * w / 4) = (3 * (T : ℝ) ^ (-(τ - τ * w / 4))) * (T : ℝ) ^ τ := by
      rw [mul_assoc, ← Real.rpow_add hTpos]; ring_nf
    have : (3 * (T : ℝ) ^ (-(τ - τ * w / 4))) * (T : ℝ) ^ τ ≤ (T : ℝ) ^ τ := by
      have := Real.rpow_nonneg hTpos.le τ
      nlinarith
    linarith
  -- `η` from the Baker bound
  set mmax : ℝ := d.factorial * (4 * L) * R * (Q : ℝ) ^ d * (H : ℝ) ^ (d - 1) with hmmax
  have hmmax1 : 1 ≤ mmax := by
    have hR1 : (1 : ℝ) ≤ R := le_trans (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ hℓpos.le hℓ1 (n := 2)]) hR2
    have hQ1' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    have hH1' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hf : (1 : ℝ) ≤ d.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
    have hQd : (1 : ℝ) ≤ (Q : ℝ) ^ d := one_le_pow₀ hQ1'
    have hHd : (1 : ℝ) ≤ (H : ℝ) ^ (d - 1) := one_le_pow₀ hH1'
    have h4 : (1 : ℝ) ≤ d.factorial * (4 * L) :=
      one_le_mul_of_one_le_of_one_le hf (one_le_mul_of_one_le_of_one_le (by norm_num) hL')
    rw [hmmax]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h4 hR1) hQd) hHd
  set η : ℝ := cB * mmax ^ (-μ) with hη
  have hηpos : 0 < η := by rw [hη]; positivity
  -- `mmax ≤ 4 d! T^{2dτ}`, so `1/(η T) ≤ cB⁻¹ (4 d!)^μ T^{-1/2}`
  have hmmax_le : mmax ≤ 4 * L * d.factorial * (T : ℝ) ^ (2 * d * τ) := by
    have hQd : (Q : ℝ) ^ d ≤ ((T : ℝ) ^ τ) ^ d := pow_le_pow_left₀ (by positivity) hQT d
    have hHd : (H : ℝ) ^ (d - 1) ≤ ((T : ℝ) ^ τ) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hHle _
    have e : (T : ℝ) ^ τ * ((T : ℝ) ^ τ) ^ d * ((T : ℝ) ^ τ) ^ (d - 1) = (T : ℝ) ^ (2 * d * τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le,
        ← Real.rpow_mul hTpos.le, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1
      push_cast [Nat.cast_sub hd]
      ring
    rw [hmmax, ← e]
    have h0 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
    have h4L : (0 : ℝ) ≤ 4 * L := by positivity
    calc (d.factorial : ℝ) * (4 * L) * R * (Q : ℝ) ^ d * (H : ℝ) ^ (d - 1)
        ≤ d.factorial * (4 * L) * (T : ℝ) ^ τ * ((T : ℝ) ^ τ) ^ d *
            ((T : ℝ) ^ τ) ^ (d - 1) := by
          gcongr
      _ = 4 * L * d.factorial * ((T : ℝ) ^ τ * ((T : ℝ) ^ τ) ^ d * ((T : ℝ) ^ τ) ^ (d - 1)) := by
          ring
  have hηinv : 1 / (η * T) ≤ cB⁻¹ * (4 * L * d.factorial) ^ μ * (T : ℝ) ^ (-τ) := by
    have hmμ : mmax ^ μ ≤ (4 * L * d.factorial) ^ μ * (T : ℝ) ^ (1 / 2 : ℝ) := by
      calc mmax ^ μ ≤ (4 * L * d.factorial * (T : ℝ) ^ (2 * d * τ)) ^ μ :=
            Real.rpow_le_rpow (by linarith) hmmax_le (by linarith)
        _ = (4 * L * d.factorial) ^ μ * (T : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hTpos.le]
            congr 2
            rw [hτ]
            field_simp
            ring
    have e : 1 / (η * T) = cB⁻¹ * mmax ^ μ * (T : ℝ) ^ (-1 : ℝ) := by
      rw [hη, Real.rpow_neg (by linarith), Real.rpow_neg_one]
      field_simp
    rw [e]
    have hT12 : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-1 : ℝ) ≤ (T : ℝ) ^ (-τ) := by
      rw [← Real.rpow_add hTpos]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    calc cB⁻¹ * mmax ^ μ * (T : ℝ) ^ (-1 : ℝ)
        ≤ cB⁻¹ * ((4 * L * d.factorial) ^ μ * (T : ℝ) ^ (1 / 2 : ℝ)) * (T : ℝ) ^ (-1 : ℝ) := by
          gcongr
      _ = cB⁻¹ * (4 * L * d.factorial) ^ μ * ((T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-1 : ℝ)) := by
          ring
      _ ≤ cB⁻¹ * (4 * L * d.factorial) ^ μ * (T : ℝ) ^ (-τ) := by gcongr
  -- `X ≤ K1 T^{-τ}`
  have hX : wX H T η ≤ K1 * (T : ℝ) ^ (-τ) := by
    unfold wX
    have hTτpos : 0 < (T : ℝ) ^ τ := by positivity
    have hinv : (T : ℝ) ^ (-τ) = 1 / (T : ℝ) ^ τ := by rw [Real.rpow_neg hTpos.le]; ring
    have e1 : 1 / (H : ℝ) ≤ 2 * (T : ℝ) ^ (-τ) := by
      rw [hinv, div_le_iff₀ (by exact_mod_cast hH1), ← mul_div_assoc,
        div_mul_eq_mul_div, le_div_iff₀ hTτpos]
      linarith
    have e3 : (H : ℝ) / T ≤ (T : ℝ) ^ (-τ) := by
      rw [div_le_iff₀ hTpos]
      have e : (T : ℝ) ^ (-τ) * T = (T : ℝ) ^ (1 - τ) := by
        rw [show (1 - τ) = -τ + 1 by ring, Real.rpow_add hTpos, Real.rpow_one]
      rw [e]
      calc (H : ℝ) ≤ (T : ℝ) ^ τ := hHle
        _ ≤ (T : ℝ) ^ (1 - τ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    rw [hK1]
    nlinarith [hηinv, Real.rpow_nonneg hTpos.le (-τ)]
  -- the Weyl sums
  have hweyl : ∀ m : ℕ, 1 ≤ m → m < R →
      ‖∑ t ∈ range T, ex (m * x t)‖ ≤
        T * ((Cw * K1) ^ w * (T : ℝ) ^ (-(τ * w))) := by
    intro m hm1 hmR
    have hgood : ShiftGood d (4 * L * m * θ * (Q : ℝ) ^ d) H η := by
      intro bs hlen hbs
      set M : ℕ := d.factorial * (4 * L) * m * Q ^ d * bs.prod with hM
      have hbs1 : 1 ≤ bs.prod := by
        rw [Nat.one_le_iff_ne_zero, Ne, List.prod_eq_zero_iff]
        intro h0
        have := (hbs 0 h0).1
        omega
      have hM1 : 1 ≤ M := by
        rw [hM]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos d)
          (by omega)) hm1) (Nat.pow_pos hQ1)) hbs1
      have hprod : (bs.prod : ℝ) ≤ (H : ℝ) ^ (d - 1) := by
        have : bs.prod ≤ H ^ bs.length := by
          apply List.prod_le_pow_card
          intro b hb
          exact (hbs b hb).2.le
        rw [hlen] at this
        exact_mod_cast this
      have hMle : (M : ℝ) ≤ mmax := by
        rw [hM, hmmax]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hmR' : (m : ℝ) ≤ R := by exact_mod_cast hmR.le
        have h0 : (0 : ℝ) ≤ (bs.prod : ℝ) := Nat.cast_nonneg _
        gcongr
      have hbak := hBak M hM1
      have hηM : η ≤ cB * (M : ℝ) ^ (-μ) := by
        rw [hη]
        have hM0 : (0 : ℝ) < M := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hM0 hMle (by linarith)) hcB.le
      refine hηM.trans (hbak.trans (le_of_eq ?_))
      congr 1
      rw [hM]
      push_cast
      ring
    have hw' := hCw _ _ (hx m) T H η hH1 hηpos hgood
    refine hw'.trans ?_
    apply mul_le_mul_of_nonneg_left _ hTpos.le
    calc (Cw * wX H T η) ^ w ≤ (Cw * (K1 * (T : ℝ) ^ (-τ))) ^ w :=
          Real.rpow_le_rpow (by positivity [wX_nonneg H T hηpos])
            (mul_le_mul_of_nonneg_left hX (by linarith)) hw0.le
      _ = (Cw * K1) ^ w * (T : ℝ) ^ (-(τ * w)) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hTpos.le]
          ring_nf
  -- Fejér
  have hE0 : 0 ≤ (T : ℝ) * ((Cw * K1) ^ w * (T : ℝ) ^ (-(τ * w))) := by positivity
  have hRE : (R : ℝ) * ((T : ℝ) * ((Cw * K1) ^ w * (T : ℝ) ^ (-(τ * w)))) <
      ((range T).card : ℝ) / 2 := by
    rw [Finset.card_range]
    have hsplit : (T : ℝ) ^ (τ * w / 4) * (T : ℝ) ^ (-(τ * w)) = (T : ℝ) ^ (-(3 * τ * w / 4)) := by
      rw [← Real.rpow_add hTpos]; ring_nf
    have : (R : ℝ) * ((Cw * K1) ^ w * (T : ℝ) ^ (-(τ * w))) ≤
        3 * (Cw * K1) ^ w * (T : ℝ) ^ (-(3 * τ * w / 4)) := by
      rw [← hsplit]
      have := Real.rpow_nonneg hTpos.le (-(τ * w))
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Cw * K1 by positivity) w
      nlinarith
    nlinarith
  obtain ⟨t, ht, hnear⟩ := exists_near_of_weyl (range T) x c ℓ hℓpos hℓ1 R hR2 _ hweyl hRE
  exact ⟨t, Finset.mem_range.1 ht, hnear⟩

/-- **Mantissas of polynomial exponents**, assuming `BakerBound`. -/
theorem exists_mantissa_poly (hB : BakerBound) {d : ℕ} (hd : 1 ≤ d) :
    ∃ σ δ : ℝ, 0 < σ ∧ 0 < δ ∧ ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ (T : ℝ) ^ σ → ∀ a₀ r : ℕ, ∀ c ℓ : ℝ, (T : ℝ) ^ (-δ) ≤ ℓ → ℓ ≤ 1 →
      ∃ t < T, dZ (Real.logb 10 2 * (4 * ((a₀ + Q * t : ℕ) : ℝ) ^ d + r) - c) < ℓ / 2 := by
  obtain ⟨σ, δ, hσ, hδ, T₀, h⟩ := exists_mantissa_gen hB hd 1 le_rfl
  refine ⟨σ, δ, hσ, hδ, T₀, fun T hT Q hQ1 hQT a₀ r c ℓ hℓ hℓ1 => ?_⟩
  refine h T hT Q hQ1 hQT (fun t => Real.logb 10 2 * (4 * ((a₀ + Q * t : ℕ) : ℝ) ^ d + r))
    (fun m => ?_) c ℓ hℓ hℓ1
  have := polyLead_phase hd m a₀ Q r
  simpa using this

end ZeroFreePowers
