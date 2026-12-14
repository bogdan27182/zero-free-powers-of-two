import ZeroFreePowers.Prop210Disc

/-!
# Section 6: residues in an interval, by finite Fourier analysis

For a sequence `x_h` and an interval `[r₀, r₀ + ℓ)` of residues modulo `5^j`,
`|#{h < M : x_h mod 5^j ∈ [r₀, r₀+ℓ)} - M ℓ / 5^j| ≤ (1 + 2j) ∑_{v<j} B_v / 5^v`
whenever `|∑_{h<M} e(5^v t' x_h / 5^j)| ≤ B_v` for all `t'` prime to 5 (`interval_count_le`).
The frequencies are grouped by their power of five; within one group the Fourier coefficients
of the interval are bounded by the harmonic kernel of `FourierProg`. This replaces the
Erdős–Turán inequality used in the paper.
-/

namespace ZeroFreePowers

open Finset

/-- **The finite Fourier expansion** of the count of residues in an interval. -/
theorem interval_count_eq {Q M r₀ ℓ : ℕ} (hQ : 0 < Q) (hℓ : r₀ + ℓ ≤ Q) (x : ℕ → ℕ) :
    (((range M).filter (fun h => x h % Q ∈ Ico r₀ (r₀ + ℓ))).card : ℂ) =
      (1 / Q : ℂ) * ∑ t ∈ range Q, (∑ h ∈ range M, ex ((t * x h : ℕ) / Q)) *
        ∑ r ∈ Ico r₀ (r₀ + ℓ), ex ((t * (Q - r) : ℕ) / Q) := by
  have h1 : (((range M).filter (fun h => x h % Q ∈ Ico r₀ (r₀ + ℓ))).card : ℂ) =
      ∑ h ∈ range M, ∑ r ∈ Ico r₀ (r₀ + ℓ), (if x h % Q = r then (1 : ℂ) else 0) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  rw [h1]
  have h2 : ∀ h r, r ∈ Ico r₀ (r₀ + ℓ) → (if x h % Q = r then (1 : ℂ) else 0) =
      (1 / Q : ℂ) * ∑ t ∈ range Q, ex ((t * x h : ℕ) / Q) * ex ((t * (Q - r) : ℕ) / Q) := by
    intro h r hr
    rw [Finset.mem_Ico] at hr
    rw [indicator_eq hQ (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← ex_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun r hr => h2 h r hr))]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun h _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul_sum]

/-- The Fourier coefficient of an interval is a geometric sum. -/
lemma norm_sum_interval {Q r₀ ℓ t : ℕ} (hQ : 0 < Q) (hℓ : r₀ + ℓ ≤ Q) :
    ‖∑ r ∈ Ico r₀ (r₀ + ℓ), ex ((t * (Q - r) : ℕ) / Q)‖ =
      ‖∑ i ∈ range ℓ, ex ((t * i : ℕ) / Q)‖ := by
  have e1 : ∑ r ∈ Ico r₀ (r₀ + ℓ), ex ((t * (Q - r) : ℕ) / Q) =
      starRingEnd ℂ (∑ r ∈ Ico r₀ (r₀ + ℓ), ex ((t * r : ℕ) / Q)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Ico] at hr
    exact ex_mul_sub_div hQ (by omega)
  rw [e1, Complex.norm_conj, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e2 : ∀ i, ex ((t * (r₀ + i) : ℕ) / Q) = ex ((t * r₀ : ℕ) / Q) * ex ((t * i : ℕ) / Q) := by
    intro i
    rw [← ex_add]
    congr 1
    push_cast
    ring
  simp_rw [e2, ← Finset.mul_sum]
  rw [norm_mul, norm_ex, one_mul]

/-- **Residues in an interval.** -/
theorem interval_count_le {j M r₀ ℓ : ℕ} (hj : 1 ≤ j) (hℓ : r₀ + ℓ ≤ 5 ^ j) (x : ℕ → ℕ)
    (B : ℕ → ℝ)
    (hB : ∀ v < j, ∀ t', ¬ 5 ∣ t' → ‖∑ h ∈ range M, ex ((5 ^ v * t' * x h : ℕ) / 5 ^ j)‖ ≤ B v) :
    |(((range M).filter (fun h => x h % 5 ^ j ∈ Ico r₀ (r₀ + ℓ))).card : ℝ) - M * ℓ / 5 ^ j| ≤
      (1 + 2 * j) * ∑ v ∈ range j, B v / 5 ^ v := by
  set Q := 5 ^ j with hQ
  have hQ0 : 0 < Q := by positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hB0 : ∀ v < j, 0 ≤ B v := fun v hv =>
    (norm_nonneg _).trans (hB v hv 1 (by norm_num))
  set S : ℕ → ℂ := fun t => ∑ h ∈ range M, ex ((t * x h : ℕ) / Q) with hS
  set R : ℕ → ℂ := fun t => ∑ r ∈ Ico r₀ (r₀ + ℓ), ex ((t * (Q - r) : ℕ) / Q) with hR
  have heq := interval_count_eq (M := M) hQ0 hℓ x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hQ0)] at heq
  have hS0 : S 0 = M := by simp [hS, ex_zero]
  have hR0 : R 0 = ℓ := by simp [hR, ex_zero]
  change _ = (1 / Q : ℂ) * (S 0 * R 0 + ∑ t ∈ (range Q).erase 0, S t * R t) at heq
  rw [hS0, hR0, mul_add] at heq
  set z := (1 / Q : ℂ) * ∑ t ∈ (range Q).erase 0, S t * R t with hz
  set cnt := (((range M).filter (fun h => x h % Q ∈ Ico r₀ (r₀ + ℓ))).card : ℝ) with hcnt
  have hre : cnt - M * ℓ / Q = z.re := by
    have := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.add_re] at this
    rw [hcnt, this]
    have : ((1 / Q : ℂ) * (M * ℓ)).re = M * ℓ / Q := by
      rw [show (1 / Q : ℂ) * (M * ℓ) = ((M * ℓ / Q : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [this]
    ring
  have hzle : |z.re| ≤ (1 / Q) * ∑ t ∈ (range Q).erase 0, ‖S t‖ * ‖R t‖ := by
    refine (Complex.abs_re_le_norm z).trans ?_
    rw [hz, norm_mul]
    apply mul_le_mul (le_of_eq (by simp)) _ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun t _ => norm_mul _ _
  have hQc : ((Q : ℕ) : ℝ) = (5 : ℝ) ^ j := by rw [hQ]; push_cast; ring
  rw [← hQc, hre]
  refine hzle.trans ?_
  -- group the frequencies by their power of 5
  have hIcc : (range Q).erase 0 = Icc 1 (Q - 1) := by
    ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hIcc, sum_Icc_five_split (fun t => ‖S t‖ * ‖R t‖) (Q - 1) j]
  have hlast : (Q - 1) / 5 ^ j = 0 := Nat.div_eq_of_lt (by omega)
  rw [hlast, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, add_zero, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [Finset.mem_range] at hv
  set Q' := 5 ^ (j - v) with hQ'
  have hQQ : Q = 5 ^ v * Q' := by rw [hQ, hQ', ← pow_add]; congr 1; omega
  have hdiv : (Q - 1) / 5 ^ v = Q' - 1 := by
    rw [hQQ, mul_sub_one_div (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))]
  rw [hdiv]
  -- the interval coefficients
  have hRb : ∀ t' ∈ (Icc 1 (Q' - 1)).filter (fun t' => ¬ 5 ∣ t'), ‖R (5 ^ v * t')‖ ≤
      (Q' : ℝ) / (2 * ((t' % Q' : ℕ) : ℝ)) + (Q' : ℝ) / (2 * ((Q' - t' % Q' : ℕ) : ℝ)) := by
    intro t' ht'
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht'
    rw [hR]
    simp only
    rw [norm_sum_interval hQ0 hℓ]
    have hsc : ∀ i : ℕ, ex ((5 ^ v * t' * i : ℕ) / Q) = ex ((t' * i : ℕ) / Q') := by
      intro i
      congr 1
      rw [hQQ]
      have h5 : (5 : ℝ) ^ v ≠ 0 := by positivity
      have h5' : (Q' : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    simp_rw [hsc]
    apply norm_geom_le (by positivity)
    intro h
    have h5 : 5 ∣ Q' := by rw [hQ']; exact dvd_pow_self 5 (by omega)
    exact ht'.2 (h5.trans h)
  have hker : ∑ t' ∈ Icc 1 (Q' - 1),
      ((Q' : ℝ) / (2 * ((t' % Q' : ℕ) : ℝ)) + (Q' : ℝ) / (2 * ((Q' - t' % Q' : ℕ) : ℝ))) ≤
        Q' * (1 + 2 * j) := by
    have hk := kernel_sum_le (P := Q') (ℓ := j - v) (Nat.one_le_pow _ _ (by norm_num)) le_rfl
    have hsub : ∑ t' ∈ Icc 1 (Q' - 1),
        ((Q' : ℝ) / (2 * ((t' % Q' : ℕ) : ℝ)) + (Q' : ℝ) / (2 * ((Q' - t' % Q' : ℕ) : ℝ))) ≤
          ∑ m ∈ range Q', ((Q' : ℝ) / (2 * ((m : ℕ) : ℝ)) + (Q' : ℝ) / (2 * ((Q' - m : ℕ) : ℝ))) := by
      have e : ∀ t' ∈ Icc 1 (Q' - 1), t' % Q' = t' := fun t' ht' => by
        rw [Finset.mem_Icc] at ht'
        exact Nat.mod_eq_of_lt (by omega)
      rw [Finset.sum_congr rfl (fun t' ht' => by rw [e t' ht'])]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t' ht'
        simp only [Finset.mem_Icc] at ht'
        simp only [Finset.mem_range]
        omega
      · intro m _ _
        positivity
    have hjv : ((j - v : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j v
    have : (Q' : ℝ) * (1 + 2 * ((j - v : ℕ) : ℝ)) ≤ Q' * (1 + 2 * j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  set K := ∑ t' ∈ Icc 1 (Q' - 1),
      ((Q' : ℝ) / (2 * ((t' % Q' : ℕ) : ℝ)) + (Q' : ℝ) / (2 * ((Q' - t' % Q' : ℕ) : ℝ)))
  calc 1 / (Q : ℝ) * ∑ t' ∈ (Icc 1 (Q' - 1)).filter (fun t' => ¬ 5 ∣ t'),
        ‖S (5 ^ v * t')‖ * ‖R (5 ^ v * t')‖
      ≤ 1 / (Q : ℝ) * ∑ t' ∈ (Icc 1 (Q' - 1)).filter (fun t' => ¬ 5 ∣ t'),
          B v * ((Q' : ℝ) / (2 * ((t' % Q' : ℕ) : ℝ)) +
            (Q' : ℝ) / (2 * ((Q' - t' % Q' : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro t' ht'
        have hk5 := (Finset.mem_filter.1 ht').2
        refine mul_le_mul ?_ (hRb t' ht') (norm_nonneg _) (hB0 v hv)
        have := hB v hv t' hk5
        rw [← hQc] at this
        simpa [hS, mul_assoc] using this
    _ ≤ 1 / (Q : ℝ) * (B v * K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro t' _ _
        exact mul_nonneg (hB0 v hv) (by positivity)
    _ ≤ 1 / (Q : ℝ) * (B v * (Q' * (1 + 2 * j))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hker (hB0 v hv)
    _ = (1 + 2 * j) * (B v / 5 ^ v) := by
        rw [hQQ]
        push_cast
        have h5 : (5 : ℝ) ^ v ≠ 0 := by positivity
        have h5' : (Q' : ℝ) ≠ 0 := by positivity
        field_simp

end ZeroFreePowers
