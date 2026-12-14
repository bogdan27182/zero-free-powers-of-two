import ZeroFreePowers.Prop210Disc

/-!
# Proposition 2.10: the bound for one pattern (assembly)

`TcountP_le`: for a pattern `p` with `p 0 = false`, `s ≥ 1`, `A ≥ 2s` and `5 ∤ dd`,
`T ≤ (10^18 (100 C)^2)^(c+1) (1 + 2s)^12 (L α^(2s) + (5η)^s)`, under Certificate 4 with
constants `C ≤ 5.12`, `η ≥ 1`, `1.8 λ ≤ 5η` and `λ² ≤ 25 η`.
-/

namespace ZeroFreePowers

open Finset

lemma alg_small {C η : ℝ} (hC : 1 ≤ C) (hl2 : lam ^ 2 ≤ 5 * (5 * η)) {h s e : ℕ} (hse : s ≤ e) :
    (10 ^ 12 : ℝ) ^ (h + 1) * lam ^ (2 * s) ≤
      5 ^ e * (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 9 *
        (5 * η) ^ s) := by
  have hlam := lam_pos
  have h5η : 0 ≤ 5 * η := by nlinarith [sq_nonneg lam]
  have e1 : lam ^ (2 * s) ≤ 5 ^ e * (5 * η) ^ s := by
    calc lam ^ (2 * s) = (lam ^ 2) ^ s := by rw [pow_mul]
      _ ≤ (5 * (5 * η)) ^ s := pow_le_pow_left₀ (by positivity) hl2 s
      _ = 5 ^ s * (5 * η) ^ s := by rw [mul_pow]
      _ ≤ 5 ^ e * (5 * η) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hse) (by positivity)
  have e2 : (10 ^ 12 : ℝ) ^ (h + 1) ≤ 51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) *
      (1 + 2 * (s : ℝ)) ^ 9 := by
    have h1 : (10 ^ 12 : ℝ) ^ (h + 1) ≤ (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) := by
      apply pow_le_pow_left₀ (by norm_num)
      have : (1 : ℝ) ≤ (100 * C) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have h2 : (1 : ℝ) ≤ 51200 * (1 + 2 * (s : ℝ)) ^ 9 := by
      have : (1 : ℝ) ≤ (1 + 2 * (s : ℝ)) ^ 9 :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
      linarith
    have h3 : (0 : ℝ) ≤ (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) := by positivity
    nlinarith
  calc (10 ^ 12 : ℝ) ^ (h + 1) * lam ^ (2 * s)
      ≤ (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 9) *
          (5 ^ e * (5 * η) ^ s) := mul_le_mul e2 e1 (by positivity) (by positivity)
    _ = _ := by ring

lemma alg_big {C η : ℝ} (hC : 1 ≤ C) (hη : 1 ≤ η) (hlη : 18 / 10 * lam ≤ 5 * η) {h e r : ℕ} :
    5 ^ (e + r) * ((10 ^ 12) ^ (h + 1) * lam ^ e) * (18 / 10) ^ e *
        (51200 * (1 + ((e + r : ℕ) : ℝ)) ^ 9 * (100 * C) ^ (2 * h) * η ^ r) ≤
      5 ^ e * (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * ((e + r : ℕ) : ℝ)) ^ 9 *
        (5 * η) ^ (e + r)) := by
  have hlam := lam_pos
  have hK : (1 : ℝ) ≤ (100 * C) ^ 2 := one_le_pow₀ (by linarith)
  have e1 : (18 / 10 * lam) ^ e ≤ (5 * η) ^ e := pow_le_pow_left₀ (by positivity) hlη e
  have e2 : (100 * C) ^ (2 * h) ≤ ((100 * C) ^ 2) ^ (h + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have e3 : (1 + ((e + r : ℕ) : ℝ)) ^ 9 ≤ (1 + 2 * ((e + r : ℕ) : ℝ)) ^ 9 :=
    pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg (e + r) : (0 : ℝ) ≤ _)]) 9
  calc 5 ^ (e + r) * ((10 ^ 12) ^ (h + 1) * lam ^ e) * (18 / 10) ^ e *
        (51200 * (1 + ((e + r : ℕ) : ℝ)) ^ 9 * (100 * C) ^ (2 * h) * η ^ r)
      = 5 ^ e * (51200 * (10 ^ 12) ^ (h + 1) * ((100 * C) ^ (2 * h)) *
          (1 + ((e + r : ℕ) : ℝ)) ^ 9 * ((18 / 10 * lam) ^ e * (5 * η) ^ r)) := by
        rw [mul_pow, mul_pow, pow_add]; ring
    _ ≤ 5 ^ e * (51200 * (10 ^ 12) ^ (h + 1) * ((100 * C) ^ 2) ^ (h + 1) *
          (1 + 2 * ((e + r : ℕ) : ℝ)) ^ 9 * ((5 * η) ^ e * (5 * η) ^ r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul _ (mul_le_mul_of_nonneg_right e1 (by positivity)) (by positivity)
          (by positivity)
        apply mul_le_mul _ e3 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = _ := by rw [pow_add (5 * η), mul_pow (10 ^ 12 : ℝ)]; ring

/-- The final algebra of the bound for one pattern. -/
lemma final_alg {C η Lr E Pr : ℝ} {h s : ℕ} (hC : 1 ≤ C) (hη : 1 ≤ η) (hL : 0 ≤ Lr)
    (hPval : Pr = 4 / 5 * 5 ^ (2 * s))
    (hEle : E ≤ (10 ^ 12) ^ (h + 1) * lam ^ (2 * s)) :
    Lr * E / Pr + ((2 * s : ℕ) : ℝ) * (4 * (1 + 2 * ((2 * s : ℕ) : ℝ)) *
        (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 9 * (5 * η) ^ s) +
          3 * Lr * E / Pr) ≤
      (10 ^ 18 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 12 *
        (Lr * (lam / 5) ^ (2 * s) + (5 * η) ^ s) := by
  have hlam := lam_pos
  have hEP : E / Pr ≤ 5 / 4 * ((10 ^ 12) ^ (h + 1) * (lam / 5) ^ (2 * s)) := by
    rw [hPval, div_le_iff₀ (by positivity), div_pow]
    calc E ≤ (10 ^ 12) ^ (h + 1) * lam ^ (2 * s) := hEle
      _ = 5 / 4 * ((10 ^ 12) ^ (h + 1) * (lam ^ (2 * s) / 5 ^ (2 * s))) *
            (4 / 5 * 5 ^ (2 * s)) := by field_simp
  set K := (10 ^ 18 * (100 * C) ^ 2 : ℝ) with hK
  have hC2 : (1 : ℝ) ≤ (100 * C) ^ 2 := one_le_pow₀ (by linarith)
  have hK1 : (10 ^ 6 : ℝ) * (10 ^ 12) ^ (h + 1) ≤ K ^ (h + 1) := by
    calc (10 ^ 6 : ℝ) * (10 ^ 12) ^ (h + 1) ≤ (10 ^ 6) ^ (h + 1) * (10 ^ 12) ^ (h + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = (10 ^ 18) ^ (h + 1) := by rw [← mul_pow]; norm_num
      _ ≤ K ^ (h + 1) := by
          apply pow_le_pow_left₀ (by norm_num)
          rw [hK]
          have : (10 ^ 18 : ℝ) * 1 ≤ 10 ^ 18 * (100 * C) ^ 2 :=
            mul_le_mul_of_nonneg_left hC2 (by norm_num)
          linarith
  have hK2 : (10 ^ 6 : ℝ) * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) ≤ K ^ (h + 1) := by
    calc (10 ^ 6 : ℝ) * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1)
        ≤ (10 ^ 6) ^ (h + 1) * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = K ^ (h + 1) := by rw [← mul_pow, hK]; ring
  have hs00 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs0 : (1 : ℝ) ≤ 1 + 2 * (s : ℝ) := by linarith
  have hpoly1 : (1 + 6 * (s : ℝ)) * (5 / 4) ≤ 10 ^ 6 * (1 + 2 * (s : ℝ)) ^ 12 := by
    have h1 : (1 + 2 * (s : ℝ)) ≤ (1 + 2 * (s : ℝ)) ^ 12 := le_self_pow₀ hs0 (by norm_num)
    have h2 : (1 + 6 * (s : ℝ)) * (5 / 4) ≤ 4 * (1 + 2 * s) := by linarith
    linarith
  have hpoly2 : 8 * (s : ℝ) * (1 + 4 * s) * 51200 * (1 + 2 * (s : ℝ)) ^ 9 ≤
      10 ^ 6 * (1 + 2 * (s : ℝ)) ^ 12 := by
    have h1 : 8 * (s : ℝ) * (1 + 4 * s) ≤ 16 * (1 + 2 * (s : ℝ)) ^ 2 := by
      have e : 16 * (1 + 2 * (s : ℝ)) ^ 2 = 8 * s * (1 + 4 * s) + (16 + 56 * s + 32 * s ^ 2) := by
        ring
      rw [e]
      have : 0 ≤ 16 + 56 * (s : ℝ) + 32 * s ^ 2 := by positivity
      linarith
    have h2 : (1 + 2 * (s : ℝ)) ^ 11 ≤ (1 + 2 * (s : ℝ)) ^ 12 :=
      pow_le_pow_right₀ hs0 (by norm_num)
    have h3 : (0 : ℝ) ≤ (1 + 2 * (s : ℝ)) ^ 9 := by positivity
    calc 8 * (s : ℝ) * (1 + 4 * s) * 51200 * (1 + 2 * (s : ℝ)) ^ 9
        ≤ 16 * (1 + 2 * (s : ℝ)) ^ 2 * 51200 * (1 + 2 * (s : ℝ)) ^ 9 := by
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = 819200 * (1 + 2 * (s : ℝ)) ^ 11 := by ring
      _ ≤ 10 ^ 6 * (1 + 2 * (s : ℝ)) ^ 12 := by
          have : (0 : ℝ) ≤ (1 + 2 * (s : ℝ)) ^ 11 := by positivity
          linarith
  have h5η0 : (0 : ℝ) ≤ (5 * η) ^ s := by
    have : (0 : ℝ) ≤ 5 * η := by linarith
    positivity
  set α := lam / 5 with hα
  set B2 := (10 ^ 12 * (100 * C) ^ 2 : ℝ) ^ (h + 1) with hB2
  have hB20 : 0 ≤ B2 := by positivity
  set M1 := (10 ^ 12 : ℝ) ^ (h + 1) * α ^ (2 * s) with hM1
  calc Lr * E / Pr + ((2 * s : ℕ) : ℝ) * (4 * (1 + 2 * ((2 * s : ℕ) : ℝ)) *
        (51200 * B2 * (1 + 2 * (s : ℝ)) ^ 9 * (5 * η) ^ s) + 3 * Lr * E / Pr)
      = (1 + 6 * (s : ℝ)) * Lr * (E / Pr) +
          (8 * (s : ℝ) * (1 + 4 * s) * 51200 * (1 + 2 * (s : ℝ)) ^ 9) * B2 * (5 * η) ^ s := by
        push_cast; ring
    _ ≤ (1 + 6 * (s : ℝ)) * Lr * (5 / 4 * M1) +
          (8 * (s : ℝ) * (1 + 4 * s) * 51200 * (1 + 2 * (s : ℝ)) ^ 9) * B2 * (5 * η) ^ s := by
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_left hEP (by positivity)
    _ = ((1 + 6 * (s : ℝ)) * (5 / 4)) * (10 ^ 12) ^ (h + 1) * (Lr * α ^ (2 * s)) +
          (8 * (s : ℝ) * (1 + 4 * s) * 51200 * (1 + 2 * (s : ℝ)) ^ 9) * B2 * (5 * η) ^ s := by
        rw [hM1]; ring
    _ ≤ (10 ^ 6 * (1 + 2 * (s : ℝ)) ^ 12) * (10 ^ 12) ^ (h + 1) * (Lr * α ^ (2 * s)) +
          (10 ^ 6 * (1 + 2 * (s : ℝ)) ^ 12) * B2 * (5 * η) ^ s := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpoly1 (by positivity)
        · apply mul_le_mul_of_nonneg_right _ h5η0
          exact mul_le_mul_of_nonneg_right hpoly2 hB20
    _ = (1 + 2 * (s : ℝ)) ^ 12 * ((10 ^ 6 * (10 ^ 12) ^ (h + 1)) * (Lr * α ^ (2 * s)) +
          (10 ^ 6 * B2) * (5 * η) ^ s) := by ring
    _ ≤ (1 + 2 * (s : ℝ)) ^ 12 * (K ^ (h + 1) * (Lr * α ^ (2 * s)) +
          K ^ (h + 1) * (5 * η) ^ s) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hK1 (by positivity)
        · exact mul_le_mul_of_nonneg_right hK2 h5η0
    _ = K ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 12 * (Lr * α ^ (2 * s) + (5 * η) ^ s) := by ring

/-- The frequency sum for one class `e`, as a separate step. -/
lemma class_le {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hC5 : C ≤ 512 / 100)
    (hη : 1 ≤ η) (hlη : 18 / 10 * lam ≤ 5 * η) (hl2 : lam ^ 2 ≤ 5 * (5 * η))
    {p : ℕ → Bool} (hp : p 0 = false) {s A dd L e : ℕ} (hs : 1 ≤ s) (hdd : ¬ 5 ∣ dd)
    (he : e < 2 * s) {E : ℝ} (hE : E = ((SwP p (2 * s)).card : ℝ))
    (hS : Admissible (2 * s) (SwP p (2 * s))) :
    ∑ k' ∈ (Icc 1 ((period (2 * s) - 1) / 5 ^ e)).filter (fun k' => ¬ 5 ∣ k'),
        ‖GsumS (period (2 * s)) (fun i => A + dd * i) L (5 ^ e * k')‖ *
          ‖PhiS (2 * s) (SwP p (2 * s)) (5 ^ e * k')‖ ≤
      period (2 * s) * (4 * (1 + 2 * ((2 * s : ℕ) : ℝ)) *
        (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (cnt p (2 * s) + 1) * (1 + 2 * (s : ℝ)) ^ 9 *
          (5 * η) ^ s) + 3 * L * E / period (2 * s)) := by
  set j := 2 * s with hj
  set P := period j with hP
  set h := cnt p j with hh
  set Bu := 51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (h + 1) * (1 + 2 * (s : ℝ)) ^ 9 * (5 * η) ^ s
    with hBu
  have hlam := lam_pos
  have hP0 : 0 < P := period_pos j
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hE0 : 0 ≤ E := by rw [hE]; exact Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hBu0 : 0 ≤ Bu := by
    have : 0 ≤ 5 * η := by linarith
    positivity
  have hEle : E ≤ (10 ^ 12) ^ (h + 1) * lam ^ j := by
    rw [hE, card_SwP]; exact fibP_le j p 0
  have hextra : 0 ≤ 3 * (L : ℝ) * E / P := div_nonneg (mul_nonneg (by positivity) hE0) hPr.le
  rcases Nat.lt_or_ge (j - 2) e with hlast | hgen
  · -- `e = j - 1`: three resonant frequencies
    have he1 : e = j - 1 := by omega
    have hdiv : (P - 1) / 5 ^ e = 3 := by
      have : P = 5 ^ e * 4 := by rw [hP, he1]; unfold period; ring
      rw [this, mul_sub_one_div (Nat.one_le_pow _ _ (by norm_num)) (by norm_num)]
    rw [hdiv]
    calc ∑ k' ∈ (Icc 1 3).filter (fun k' => ¬ 5 ∣ k'),
          ‖GsumS P (fun i => A + dd * i) L (5 ^ e * k')‖ * ‖PhiS j (SwP p j) (5 ^ e * k')‖
        ≤ ∑ k' ∈ Icc 1 3, (L : ℝ) * E := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
          apply Finset.sum_le_sum
          intro k' _
          refine mul_le_mul (norm_GsumS_le_L _ _ _ _) ?_ (norm_nonneg _) hL0
          rw [hE]
          exact norm_PhiS_le (by omega) hS _
      _ = 3 * L * E := by simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
      _ ≤ P * (4 * (1 + 2 * (j : ℝ)) * Bu + 3 * L * E / P) := by
          have e1 : (P : ℝ) * (3 * L * E / P) = 3 * L * E := by field_simp
          have e2 : 0 ≤ (P : ℝ) * (4 * (1 + 2 * (j : ℝ)) * Bu) := by positivity
          rw [mul_add, e1]
          linarith
  · -- `ℓ = j - e ≥ 2`
    set ℓ := j - e with hℓ
    have hℓ2 : 2 ≤ ℓ := by omega
    have hjeℓ : j = e + ℓ := by omega
    have hPe : P = 5 ^ e * period ℓ := by rw [hP, hjeℓ, period_add (by omega)]
    have hdiv : (P - 1) / 5 ^ e = period ℓ - 1 := by
      rw [hPe, mul_sub_one_div (Nat.one_le_pow _ _ (by norm_num)) (period_pos ℓ)]
    rw [hdiv]
    have hΦ : ∀ k', ¬ 5 ∣ k' → ‖PhiS j (SwP p j) (5 ^ e * k')‖ ≤ 5 ^ e * Bu := by
      intro k' hk'
      rcases Nat.lt_or_ge e s with hes | hes
      · obtain ⟨r, hr⟩ : ∃ r, s = e + r := ⟨s - e, by omega⟩
        have hr1 : 1 ≤ r := by omega
        have hS' : Admissible (2 * (e + r)) (SwP p (2 * (e + r))) := by
          rw [← hr]; exact hS
        have hb := PhiS_big_le hA hC hC5 hη hp (d := e) (r := r) hr1 hk' hS'
        have ha := alg_big hC hη hlη (h := cnt p (2 * (e + r))) (e := e) (r := r)
        rw [← hr] at hb ha
        exact hb.trans ha
      · calc ‖PhiS j (SwP p j) (5 ^ e * k')‖ ≤ E := by rw [hE]; exact norm_PhiS_le (by omega) hS _
          _ ≤ (10 ^ 12) ^ (h + 1) * lam ^ j := hEle
          _ ≤ 5 ^ e * Bu := alg_small hC hl2 (h := h) hes
    have hG : ∀ k', ¬ 5 ∣ k' → ‖GsumS P (fun i => A + dd * i) L (5 ^ e * k')‖ ≤
        (period ℓ : ℝ) / (2 * ((k' * dd % period ℓ : ℕ) : ℝ)) +
          (period ℓ : ℝ) / (2 * ((period ℓ - k' * dd % period ℓ : ℕ) : ℝ)) := by
      intro k' hk'
      have := norm_G_le (e := e) (ℓ := ℓ) (A := A) (L := L) hℓ2 hdd hk'
      rw [← hjeℓ] at this
      exact this
    have hker := kern_sum_le (ℓ := ℓ) (by omega) hdd
    set kern : ℕ → ℝ := fun k' => (period ℓ : ℝ) / (2 * ((k' * dd % period ℓ : ℕ) : ℝ)) +
      (period ℓ : ℝ) / (2 * ((period ℓ - k' * dd % period ℓ : ℕ) : ℝ)) with hkern
    have hkern0 : ∀ k', 0 ≤ kern k' := fun k' => by simp only [hkern]; positivity
    calc ∑ k' ∈ (Icc 1 (period ℓ - 1)).filter (fun k' => ¬ 5 ∣ k'),
          ‖GsumS P (fun i => A + dd * i) L (5 ^ e * k')‖ * ‖PhiS j (SwP p j) (5 ^ e * k')‖
        ≤ ∑ k' ∈ (Icc 1 (period ℓ - 1)).filter (fun k' => ¬ 5 ∣ k'), kern k' * (5 ^ e * Bu) := by
          apply Finset.sum_le_sum
          intro k' hk'
          have hk5 := (Finset.mem_filter.1 hk').2
          exact mul_le_mul (hG k' hk5) (hΦ k' hk5) (norm_nonneg _) (hkern0 k')
      _ ≤ ∑ k' ∈ Icc 1 (period ℓ - 1), kern k' * (5 ^ e * Bu) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => mul_nonneg (hkern0 k) (by positivity))
      _ = (∑ k' ∈ Icc 1 (period ℓ - 1), kern k') * (5 ^ e * Bu) := by rw [Finset.sum_mul]
      _ ≤ (4 * period ℓ * (1 + 2 * ℓ)) * (5 ^ e * Bu) :=
          mul_le_mul_of_nonneg_right hker (by positivity)
      _ = ((5 : ℝ) ^ e * period ℓ) * (4 * (1 + 2 * (ℓ : ℝ)) * Bu) := by ring
      _ ≤ ((5 : ℝ) ^ e * period ℓ) * (4 * (1 + 2 * (j : ℝ)) * Bu) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hBu0
          have : (ℓ : ℝ) ≤ j := by exact_mod_cast (show ℓ ≤ j by omega)
          linarith
      _ = P * (4 * (1 + 2 * (j : ℝ)) * Bu) := by rw [hPe]; push_cast; ring
      _ ≤ P * (4 * (1 + 2 * (j : ℝ)) * Bu + 3 * L * E / P) := by
          apply mul_le_mul_of_nonneg_left _ hPr.le
          linarith

/-- **The bound for one pattern.** -/
theorem TcountP_le {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hC5 : C ≤ 512 / 100)
    (hη : 1 ≤ η) (hlη : 18 / 10 * lam ≤ 5 * η) (hl2 : lam ^ 2 ≤ 5 * (5 * η))
    {p : ℕ → Bool} (hp : p 0 = false) {s A dd L : ℕ} (hs : 1 ≤ s) (hA2 : 2 * s ≤ A)
    (hdd : ¬ 5 ∣ dd) :
    (TcountS (2 * s) (SwP p (2 * s)) (fun i => A + dd * i) L : ℝ) ≤
      (10 ^ 18 * (100 * C) ^ 2) ^ (cnt p (2 * s) + 1) * (1 + 2 * (s : ℝ)) ^ 12 *
        (L * (lam / 5) ^ (2 * s) + (5 * η) ^ s) := by
  have hS : Admissible (2 * s) (SwP p (2 * s)) := fun x hx =>
    ⟨(mem_pw.1 (mem_SwP.1 hx).1).1, (mem_SwP.1 hx).2, not_five_dvd_of_mem_SwP hp (by omega) hx⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((SwP p (2 * s)).card : ℝ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Nat.cast_nonneg _
  have hEle : E ≤ (10 ^ 12) ^ (cnt p (2 * s) + 1) * lam ^ (2 * s) := by
    rw [hE, card_SwP]; exact fibP_le (2 * s) p 0
  have hP0 : 0 < period (2 * s) := period_pos _
  have hPr : (0 : ℝ) < period (2 * s) := by exact_mod_cast hP0
  have hPval : (period (2 * s) : ℝ) = 4 / 5 * 5 ^ (2 * s) := by
    unfold period
    push_cast
    rw [show (5 : ℝ) ^ (2 * s) = 5 * 5 ^ (2 * s - 1) by rw [← pow_succ']; congr 1; omega]
    ring
  have hT := TcountS_le (S := SwP p (2 * s)) (n := fun i => A + dd * i) (L := L) (by omega) hS
    (fun i => by omega)
  rw [← hE] at hT
  set f : ℕ → ℝ := fun k => ‖GsumS (period (2 * s)) (fun i => A + dd * i) L k‖ *
    ‖PhiS (2 * s) (SwP p (2 * s)) k‖ with hf
  set Y := 4 * (1 + 2 * ((2 * s : ℕ) : ℝ)) *
    (51200 * (10 ^ 12 * (100 * C) ^ 2) ^ (cnt p (2 * s) + 1) * (1 + 2 * (s : ℝ)) ^ 9 *
      (5 * η) ^ s) + 3 * L * E / period (2 * s) with hY
  have hsplit : ∑ k ∈ (range (period (2 * s))).erase 0, f k = ∑ e ∈ range (2 * s),
      ∑ k' ∈ (Icc 1 ((period (2 * s) - 1) / 5 ^ e)).filter (fun k' => ¬ 5 ∣ k'),
        f (5 ^ e * k') := by
    have hIcc : (range (period (2 * s))).erase 0 = Icc 1 (period (2 * s) - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hIcc, sum_Icc_five_split f (period (2 * s) - 1) (2 * s)]
    have hlt : (period (2 * s) - 1) / 5 ^ (2 * s) = 0 := by
      apply Nat.div_eq_of_lt
      have : period (2 * s) ≤ 5 ^ (2 * s) := by
        unfold period
        calc 4 * 5 ^ (2 * s - 1) ≤ 5 * 5 ^ (2 * s - 1) := by omega
          _ = 5 ^ (2 * s) := by rw [← pow_succ']; congr 1; omega
      omega
    rw [hlt, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, add_zero]
  have herr : 1 / (period (2 * s) : ℝ) * ∑ k ∈ (range (period (2 * s))).erase 0, f k ≤
      ((2 * s : ℕ) : ℝ) * Y := by
    rw [hsplit]
    calc 1 / (period (2 * s) : ℝ) * ∑ e ∈ range (2 * s),
          ∑ k' ∈ (Icc 1 ((period (2 * s) - 1) / 5 ^ e)).filter (fun k' => ¬ 5 ∣ k'),
            f (5 ^ e * k')
        ≤ 1 / (period (2 * s) : ℝ) * ∑ _e ∈ range (2 * s), (period (2 * s) : ℝ) * Y := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro e he
          exact class_le hA hC hC5 hη hlη hl2 hp hs hdd (Finset.mem_range.1 he) hE hS
      _ = ((2 * s : ℕ) : ℝ) * Y := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hfin := final_alg (h := cnt p (2 * s)) (s := s) hC hη (Nat.cast_nonneg L) hPval hEle
  calc (TcountS (2 * s) (SwP p (2 * s)) (fun i => A + dd * i) L : ℝ)
      ≤ L * E / period (2 * s) + 1 / (period (2 * s) : ℝ) *
          ∑ k ∈ (range (period (2 * s))).erase 0, f k := hT
    _ ≤ L * E / period (2 * s) + ((2 * s : ℕ) : ℝ) * Y := by linarith
    _ ≤ _ := hfin

end ZeroFreePowers
