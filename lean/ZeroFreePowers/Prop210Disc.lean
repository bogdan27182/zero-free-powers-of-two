import ZeroFreePowers.FourierProg

/-!
# Proposition 2.10: the bound for one pattern of zeros

For a pattern `p` with `p 0 = false`, `j = 2s`, `A ≥ j` and `5 ∤ dd`, the number of `i < L` for
which the last `j` digits of `2^(A + dd i)` are zero exactly at the marked positions is at most
`K^(c+1) (1 + 2s)^12 (L α^(2s) + (5η)^s)` (`TcountP_le`), with `c` the number of marked positions,
`α = λ/5` and `K = 10^18 (100 C)^2`.

The frequencies `k = 5^e k'` (`5 ∤ k'`) are grouped by `e`. For `e ≤ j - 2` the kernel
`|∑_i e(k dd i / P_j)| = |∑_i e(k' dd i / P_ℓ)|` (`ℓ = j - e ≥ 2`) is summed over `k'` through the
fibres of `k' ↦ k' dd mod P_ℓ`, which have at most four elements (`fibre_sum_le`); this is the
harmonic bound `O(ℓ P_ℓ)` (`kernel_sum_le`). The character sums are bounded by `|𝒮_j(p)|` for
`e ≥ s`, and by Proposition 2.3 with Certificates 1 and 4 for `e < s` (`PhiS_big_le`). For
`e = j - 1` the at most three resonant frequencies are bounded by `L |𝒮_j(p)|`.
-/

namespace ZeroFreePowers

open Finset

lemma period_add {e ℓ : ℕ} (hℓ : 1 ≤ ℓ) : period (e + ℓ) = 5 ^ e * period ℓ := by
  unfold period
  rw [show e + ℓ - 1 = e + (ℓ - 1) by omega, pow_add]
  ring

lemma mul_sub_one_div {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (a * b - 1) / a = b - 1 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : a * (b' + 1) = a * b' + a := by ring
  rw [e, Nat.add_sub_cancel]
  apply Nat.div_eq_of_lt_le
  · have : b' * a = a * b' := mul_comm _ _
    omega
  · have : (b' + 1) * a = a * b' + a := by ring
    omega

/-- The fibres of `k' ↦ k' dd mod P_ℓ` on `[1, P_ℓ)` have at most four elements. -/
lemma fibre_sum_le {ℓ dd : ℕ} (hdd : ¬ 5 ∣ dd) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k' ∈ Icc 1 (period ℓ - 1), f (k' * dd % period ℓ) ≤
      4 * ∑ m ∈ range (period ℓ), f m := by
  classical
  set P := period ℓ with hP
  have hP0 : 0 < P := period_pos ℓ
  set Q := 5 ^ (ℓ - 1) with hQ
  have hPQ : P = 4 * Q := rfl
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Icc 1 (P - 1)) (t := range P)
    (g := fun k' => k' * dd % P) (fun k' _ => Finset.mem_range.2 (Nat.mod_lt _ hP0)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf m)
  have hcard : ((Icc 1 (P - 1)).filter (fun k' => k' * dd % P = m)).card ≤ 4 := by
    calc ((Icc 1 (P - 1)).filter (fun k' => k' * dd % P = m)).card ≤ (range 4).card := by
          apply Finset.card_le_card_of_injOn (fun k' => k' / Q)
          · intro k' hk'
            simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk'
            simp only [Finset.coe_range, Set.mem_Iio]
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            omega
          · intro k₁ h₁ k₂ h₂ h12
            simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at h₁ h₂
            simp only at h12
            have e1 : k₁ * dd ≡ k₂ * dd [MOD Q] := by
              have : k₁ * dd ≡ k₂ * dd [MOD P] := by
                unfold Nat.ModEq
                rw [h₁.2, h₂.2]
              exact this.of_dvd ⟨4, by rw [hPQ]; ring⟩
            have e2 : k₁ ≡ k₂ [MOD Q] :=
              Nat.ModEq.cancel_right_of_coprime (coprime_five_pow hdd (ℓ - 1)).symm e1
            unfold Nat.ModEq at e2
            rw [← Nat.div_add_mod k₁ Q, ← Nat.div_add_mod k₂ Q, h12, e2]
      _ = 4 := Finset.card_range 4
  exact_mod_cast hcard

/-- The harmonic bound `∑_{m < P} (P/(2m) + P/(2(P-m))) ≤ P (1 + 2ℓ)` for `P ≤ 5^ℓ`. -/
lemma kernel_sum_le {P ℓ : ℕ} (hP : 1 ≤ P) (hPl : P ≤ 5 ^ ℓ) :
    ∑ m ∈ range P, ((P : ℝ) / (2 * ((m : ℕ) : ℝ)) + (P : ℝ) / (2 * ((P - m : ℕ) : ℝ))) ≤
      P * (1 + 2 * ℓ) := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ m ∈ range P, (P : ℝ) / (2 * ((m : ℕ) : ℝ)) ≤ P / 2 * (1 + 2 * ℓ) := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, div_zero, add_zero]
    have := sum_range_inv_le (M := P') (j := ℓ) (by omega)
    calc ∑ m ∈ range P', ((P' + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))
        = ((P' + 1 : ℕ) : ℝ) / 2 * ∑ m ∈ range P', (1 : ℝ) / (m + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          push_cast
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : ∑ m ∈ range P, (P : ℝ) / (2 * ((P - m : ℕ) : ℝ)) ≤ P / 2 * (1 + 2 * ℓ) := by
    rw [← Finset.sum_range_reflect (fun m => (P : ℝ) / (2 * ((P - m : ℕ) : ℝ))) P]
    have := sum_range_inv_le (M := P) (j := ℓ) hPl
    calc ∑ m ∈ range P, (P : ℝ) / (2 * ((P - (P - 1 - m) : ℕ) : ℝ))
        = (P : ℝ) / 2 * ∑ m ∈ range P, (1 : ℝ) / (m + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_range] at hm
          rw [show P - (P - 1 - m) = m + 1 by omega]
          push_cast
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  linarith

/-- The kernel sum over the frequencies of one conductor `5^ℓ`, `ℓ ≥ 1`. -/
lemma kern_sum_le {ℓ dd : ℕ} (hℓ : 1 ≤ ℓ) (hdd : ¬ 5 ∣ dd) :
    ∑ k' ∈ Icc 1 (period ℓ - 1),
        ((period ℓ : ℝ) / (2 * ((k' * dd % period ℓ : ℕ) : ℝ)) +
          (period ℓ : ℝ) / (2 * ((period ℓ - k' * dd % period ℓ : ℕ) : ℝ))) ≤
      4 * period ℓ * (1 + 2 * ℓ) := by
  have hPl : period ℓ ≤ 5 ^ ℓ := by
    unfold period
    calc 4 * 5 ^ (ℓ - 1) ≤ 5 * 5 ^ (ℓ - 1) := by omega
      _ = 5 ^ ℓ := by rw [← pow_succ']; congr 1; omega
  have := fibre_sum_le (ℓ := ℓ) hdd
    (fun m => (period ℓ : ℝ) / (2 * ((m : ℕ) : ℝ)) + (period ℓ : ℝ) / (2 * ((period ℓ - m : ℕ) : ℝ)))
    (fun m => by positivity)
  refine this.trans ?_
  have h2 := kernel_sum_le (period_pos ℓ) hPl
  linarith

/-- The kernel at a frequency of conductor `5^ℓ`, `ℓ ≥ 2`. -/
lemma norm_G_le {e ℓ A dd L k' : ℕ} (hℓ : 2 ≤ ℓ) (hdd : ¬ 5 ∣ dd) (hk : ¬ 5 ∣ k') :
    ‖GsumS (period (e + ℓ)) (fun i => A + dd * i) L (5 ^ e * k')‖ ≤
      (period ℓ : ℝ) / (2 * ((k' * dd % period ℓ : ℕ) : ℝ)) +
        (period ℓ : ℝ) / (2 * ((period ℓ - k' * dd % period ℓ : ℕ) : ℝ)) := by
  rw [norm_GsumS_prog, period_add (by omega)]
  have hsc : ∀ i : ℕ, ex ((5 ^ e * k' * dd * i : ℕ) / (5 ^ e * period ℓ : ℕ)) =
      ex ((k' * dd * i : ℕ) / period ℓ) := by
    intro i
    congr 1
    have h5 : (5 : ℝ) ^ e ≠ 0 := by positivity
    have hP : (period ℓ : ℝ) ≠ 0 := by exact_mod_cast (period_pos ℓ).ne'
    push_cast
    field_simp
  simp_rw [hsc]
  apply norm_geom_le (period_pos ℓ)
  intro h
  have h5P : 5 ∣ period ℓ := by
    unfold period
    exact Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) 4
  rcases (Nat.Prime.dvd_mul (by norm_num)).1 (h5P.trans h) with h' | h'
  · exact hk h'
  · exact hdd h'

lemma norm_GsumS_le_L (P : ℕ) (n : ℕ → ℕ) (L k : ℕ) : ‖GsumS P n L k‖ ≤ L := by
  unfold GsumS
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex]

/-- The number of multiples of `5^d` below `10^d` is `2^d`. -/
lemma card_mult_le (d : ℕ) : ((range (10 ^ d)).filter (fun w => 5 ^ d ∣ w)).card ≤ 2 ^ d := by
  calc ((range (10 ^ d)).filter (fun w => 5 ^ d ∣ w)).card ≤ (range (2 ^ d)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w / 5 ^ d)
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hw
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← mul_pow]
          exact hw.1
        · intro w₁ h₁ w₂ h₂ h12
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at h₁ h₂
          simp only at h12
          rw [← Nat.mul_div_cancel' h₁.2, ← Nat.mul_div_cancel' h₂.2, h12]
    _ = 2 ^ d := Finset.card_range _

/-- **The character sums of large conductor**, from Proposition 2.3 and Certificates 1, 4. -/
lemma PhiS_big_le {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hC5 : C ≤ 512 / 100)
    (hη : 1 ≤ η) {p : ℕ → Bool} (hp : p 0 = false) {d r k' : ℕ} (hr : 1 ≤ r)
    (hk : ¬ 5 ∣ k') (hS : Admissible (2 * (d + r)) (SwP p (2 * (d + r)))) :
    ‖PhiS (2 * (d + r)) (SwP p (2 * (d + r))) (5 ^ d * k')‖ ≤
      5 ^ (d + r) * ((10 ^ 12) ^ (cnt p (2 * (d + r)) + 1) * lam ^ d) * (18 / 10) ^ d *
        (51200 * (1 + ((d + r : ℕ) : ℝ)) ^ 9 * (100 * C) ^ (2 * cnt p (2 * (d + r))) * η ^ r) := by
  set s := d + r with hs
  have hs1 : 1 ≤ s := by omega
  set h := cnt p (2 * s) with hh
  have hlam := lam_pos
  rw [norm_PhiS_eq (by omega) hS]
  -- the auxiliary units
  obtain ⟨ω, hω, hω5⟩ := exists_omega hs1
  obtain ⟨ωb, hωb⟩ := exists_mul_modEq_one (e := ω) (M := 5 ^ s)
    (Nat.one_le_pow _ _ (by norm_num)) (coprime_five_pow hω5 s)
  obtain ⟨ι, hι⟩ := exists_mul_modEq_one (e := 2 ^ d) (M := 5 ^ r)
    (Nat.one_le_pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have hωb5 : ¬ 5 ∣ ωb := by
    intro h5
    have h1 : ω * ωb % 5 = 1 % 5 := hωb.of_dvd (dvd_pow_self 5 (by omega))
    have : 5 ∣ ω * ωb := Dvd.dvd.mul_left h5 ω
    omega
  have hι5 : ¬ 5 ∣ ι := by
    intro h5
    have h1 : 2 ^ d * ι % 5 = 1 % 5 := hι.of_dvd (dvd_pow_self 5 (by omega))
    have : 5 ∣ 2 ^ d * ι := Dvd.dvd.mul_left h5 _
    omega
  set u := ι * (k' * ωb * 4 ^ s) with hu
  have hu5 : ¬ 5 ∣ u := by
    intro h5
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h5 with h' | h'
    · exact hι5 h'
    · rcases (Nat.Prime.dvd_mul (by norm_num)).1 h' with h'' | h''
      · rcases (Nat.Prime.dvd_mul (by norm_num)).1 h'' with h3 | h3
        · exact hk h3
        · exact hωb5 h3
      · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h''; omega
  -- the fibre bound
  set F := ⌊((10 : ℝ) ^ 12) ^ (h + 1) * lam ^ d⌋₊ with hF
  have hFb : ∀ v : ℤ, fibP (psh p r) d v ≤ F := by
    intro v
    apply Nat.le_floor
    have h1 := fibP_le d (psh p r) v
    have hc : cnt (psh p r) d ≤ h := (cnt_psh_le p r d).trans (cntB_mono _ _ (by omega))
    have h2 : ((10 : ℝ) ^ 12) ^ (cnt (psh p r) d + 1) ≤ (10 ^ 12) ^ (h + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam.le d)
    linarith
  have hFr : (F : ℝ) ≤ (10 ^ 12) ^ (h + 1) * lam ^ d := Nat.floor_le (by positivity)
  have hcs := charSumP_le p hp (k' := k') hr hFb hω hωb hι
  rw [← hs] at hcs
  set q : ℕ → Bool := fun i => p (2 * s - 1 - i) with hq
  -- the bound for `M*`
  have hcntM : cnt (fun i => p i || psh q d i) r ≤ 2 * h := by
    have h1 := cnt_or_le p (psh q d) r
    have h2 : cnt p r ≤ h := cntB_mono _ _ (by omega)
    have h3 : cnt (psh q d) r ≤ h :=
      (cnt_psh_le q d r).trans (cnt_refl_le p (m := d + r) (N := 2 * s) (by omega))
    omega
  set Mb := 51200 * (1 + ((d + r : ℕ) : ℝ)) ^ 9 * (100 * C) ^ (2 * h) * η ^ r with hMb
  have hMstar : ∀ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w),
      MstarP p (psh q d) r u (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d) ≤ Mb := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    have ht := t_shift_mem (t := 0) hw.1 le_rfl (by norm_num)
    rw [add_zero] at ht
    refine (MstarP_le hA hC hC5 hη p (psh q d) hp r u _ hu5 ht.1 ht.2).trans ?_
    rw [hMb]
    have hK : 1 ≤ 100 * C := by linarith
    have e1 : (100 * C) ^ cnt (fun i => p i || psh q d i) r ≤ (100 * C) ^ (2 * h) :=
      pow_le_pow_right₀ hK hcntM
    have e2 : (1 + (r : ℝ)) ^ 9 ≤ (1 + ((d + r : ℕ) : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]) 9
    have e3 : 0 ≤ η ^ r := by positivity
    calc 51200 * (1 + (r : ℝ)) ^ 9 * (100 * C) ^ cnt (fun i => p i || psh q d i) r * η ^ r
        ≤ 51200 * (1 + ((d + r : ℕ) : ℝ)) ^ 9 * (100 * C) ^ (2 * h) * η ^ r := by
          apply mul_le_mul_of_nonneg_right _ e3
          apply mul_le_mul _ e1 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left e2 (by norm_num)
      _ = _ := rfl
  -- the sum over `w`
  have hsumw : ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), WtP q d w 0 *
      MstarP p (psh q d) r u (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d) ≤ (18 / 10) ^ d * Mb := by
    calc ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), WtP q d w 0 *
          MstarP p (psh q d) r u (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d)
        ≤ ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), (9 / 10 : ℝ) ^ d * Mb := by
          apply Finset.sum_le_sum
          intro w hw
          exact mul_le_mul (WtP_le_pow _ _ _ _) (hMstar w hw) (MstarP_nonneg _ _ _ _ _ _)
            (by positivity)
      _ = ((range (10 ^ d)).filter (fun w => 5 ^ d ∣ w)).card * ((9 / 10 : ℝ) ^ d * Mb) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ d * ((9 / 10 : ℝ) ^ d * Mb) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_mult_le d
      _ = (18 / 10) ^ d * Mb := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
  have hcs' : ‖∑ x ∈ SwP p (2 * s), ex ((5 ^ d * k' * dlog (2 * s) x : ℕ) / period (2 * s))‖ ≤
      5 ^ s * F * ((18 / 10) ^ d * Mb) := by
    refine hcs.trans ?_
    apply mul_le_mul_of_nonneg_left hsumw (by positivity)
  calc ‖∑ x ∈ SwP p (2 * s), ex ((5 ^ d * k' * dlog (2 * s) x : ℕ) / period (2 * s))‖
      ≤ 5 ^ s * F * ((18 / 10) ^ d * Mb) := hcs'
    _ ≤ 5 ^ s * ((10 ^ 12) ^ (h + 1) * lam ^ d) * ((18 / 10) ^ d * Mb) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hFr (by positivity)
    _ = _ := by ring

end ZeroFreePowers
