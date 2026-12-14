import ZeroFreePowers.KNodes

/-!
# Certificate 3: one residue class

`∑_{w < 10^d, 5^d ∣ w} W_d(w, 0) ≤ 1.05^d` (`certH0`).

The kernel checks, on the `128` cells of `[0,1)` and for each `m < 5`, that
`K((m+t)/10) + K((m+5+t)/10) ≤ 10.5` (`checkH0`), using the node bounds and the chord bound.
Removing the lowest frequency digit then gives the bound by induction on `d`.
-/

namespace ZeroFreePowers

open Finset

/-- The kernel check behind Certificate 3 (`N = 128` cells; node `8(128m + i)`). -/
def checkH0 : Bool :=
  (List.range 128).all fun i => (List.range 5).all fun m =>
    let a₁ := 8 * (m * 128 + i)
    let a₂ := 8 * ((m + 5) * 128 + i)
    decide (max (Kup a₁ + Kup a₂) (Kup (a₁ + 8) + Kup (a₂ + 8)) + 2 * 180740357 ≤ 105 * 10 ^ 11)

theorem checkH0_eq_true : checkH0 = true := by decide +kernel

/-- The chord bound on a cell of width `s/10240` starting at the node `n`. -/
lemma Kf_cell_le {n s : ℕ} (hns : n + s ≤ 10240) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Kf ((n + l * s) / 10240) ≤ (1 - l) * ((Kup n : ℝ) / 10 ^ 12) + l * ((Kup (n + s) : ℝ) / 10 ^ 12) +
      2369 * ((s : ℝ) / 10240) ^ 2 / 8 := by
  have h := abs_kf_chord (a := (n : ℝ) / 10240) (b := ((n + s : ℕ) : ℝ) / 10240) hl0 hl1
  rw [← Kf_eq_kf, ← Kf_eq_kf] at h
  have hu : (1 - l) * ((n : ℝ) / 10240) + l * (((n + s : ℕ) : ℝ) / 10240) = (n + l * s) / 10240 := by
    push_cast; ring
  have hba : ((n + s : ℕ) : ℝ) / 10240 - (n : ℝ) / 10240 = (s : ℝ) / 10240 := by push_cast; ring
  rw [hu, ← Kf_eq_kf, hba] at h
  have h1 := Kf_node_le (m := n) (by omega)
  have h2 := Kf_node_le (m := n + s) hns
  have hl1' : 0 ≤ 1 - l := by linarith
  calc Kf ((n + l * s) / 10240) ≤ (1 - l) * Kf ((n : ℝ) / 10240) +
        l * Kf (((n + s : ℕ) : ℝ) / 10240) + 2369 * ((s : ℝ) / 10240) ^ 2 / 8 := h
    _ ≤ _ := by gcongr

/-- **The pointwise bound.** `K((m+t)/10) + K((m+5+t)/10) ≤ 10.5` for `m < 5`, `0 ≤ t < 1`. -/
theorem Kf_pair_le {m : ℕ} (hm : m < 5) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Kf ((m + t) / 10) + Kf ((m + 5 + t) / 10) ≤ 21 / 2 := by
  set i := ⌊128 * t⌋₊ with hi
  have hi1 : (i : ℝ) ≤ 128 * t := Nat.floor_le (by positivity)
  have hi2 : 128 * t < i + 1 := Nat.lt_floor_add_one _
  have hi128 : i < 128 := by
    have : (i : ℝ) < 128 := by linarith
    exact_mod_cast this
  set l := 128 * t - i with hl
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  -- the check for this cell
  have hc := checkH0_eq_true
  unfold checkH0 at hc
  rw [List.all_eq_true] at hc
  have hc' := hc i (List.mem_range.2 hi128)
  rw [List.all_eq_true] at hc'
  have hcm := hc' m (List.mem_range.2 hm)
  simp only [decide_eq_true_eq] at hcm
  set a₁ := 8 * (m * 128 + i) with ha₁
  set a₂ := 8 * ((m + 5) * 128 + i) with ha₂
  have hcmR : ((max (Kup a₁ + Kup a₂) (Kup (a₁ + 8) + Kup (a₂ + 8)) : ℤ) : ℝ) +
      2 * 180740357 ≤ 105 * 10 ^ 11 := by exact_mod_cast hcm
  -- the two points as convex combinations of nodes
  have hu₁ : ((m : ℝ) + t) / 10 = (a₁ + l * (8 : ℕ)) / 10240 := by
    rw [ha₁, hl]; push_cast; ring
  have hu₂ : ((m : ℝ) + 5 + t) / 10 = (a₂ + l * (8 : ℕ)) / 10240 := by
    rw [ha₂, hl]; push_cast; ring
  have k₁ := Kf_cell_le (n := a₁) (s := 8) (by omega) hl0 hl1
  have k₂ := Kf_cell_le (n := a₂) (s := 8) (by omega) hl0 hl1
  rw [← hu₁] at k₁
  rw [← hu₂] at k₂
  set Mx := ((max (Kup a₁ + Kup a₂) (Kup (a₁ + 8) + Kup (a₂ + 8)) : ℤ) : ℝ) with hMx
  have hmax1 : (Kup a₁ : ℝ) + Kup a₂ ≤ Mx := by
    rw [hMx]; exact_mod_cast le_max_left (Kup a₁ + Kup a₂) (Kup (a₁ + 8) + Kup (a₂ + 8))
  have hmax2 : (Kup (a₁ + 8) : ℝ) + Kup (a₂ + 8) ≤ Mx := by
    rw [hMx]; exact_mod_cast le_max_right (Kup a₁ + Kup a₂) (Kup (a₁ + 8) + Kup (a₂ + 8))
  have hpad : 2369 * (((8 : ℕ) : ℝ) / 10240) ^ 2 / 8 ≤ 180740357 / 10 ^ 12 := by norm_num
  have hl1' : 0 ≤ 1 - l := by linarith
  have hA : (1 - l) * ((Kup a₁ : ℝ) + Kup a₂) + l * ((Kup (a₁ + 8) : ℝ) + Kup (a₂ + 8)) ≤ Mx := by
    have h1 := mul_le_mul_of_nonneg_left hmax1 hl1'
    have h2 := mul_le_mul_of_nonneg_left hmax2 hl0
    nlinarith
  have hS : (0 : ℝ) < 10 ^ 12 := by norm_num
  have e : (1 - l) * ((Kup a₁ : ℝ) / 10 ^ 12) + l * ((Kup (a₁ + 8) : ℝ) / 10 ^ 12) +
      2369 * (((8 : ℕ) : ℝ) / 10240) ^ 2 / 8 + ((1 - l) * ((Kup a₂ : ℝ) / 10 ^ 12) +
      l * ((Kup (a₂ + 8) : ℝ) / 10 ^ 12) + 2369 * (((8 : ℕ) : ℝ) / 10240) ^ 2 / 8) =
      ((1 - l) * ((Kup a₁ : ℝ) + Kup a₂) + l * ((Kup (a₁ + 8) : ℝ) + Kup (a₂ + 8))) / 10 ^ 12 +
        2 * (2369 * (((8 : ℕ) : ℝ) / 10240) ^ 2 / 8) := by ring
  have hfin : Mx / 10 ^ 12 + 2 * (180740357 / 10 ^ 12) ≤ 21 / 2 := by
    rw [show Mx / 10 ^ 12 + 2 * (180740357 / 10 ^ 12) = (Mx + 2 * 180740357) / 10 ^ 12 by ring,
      div_le_iff₀ hS]
    linarith
  have hdiv : ((1 - l) * ((Kup a₁ : ℝ) + Kup a₂) + l * ((Kup (a₁ + 8) : ℝ) + Kup (a₂ + 8))) / 10 ^ 12
      ≤ Mx / 10 ^ 12 := div_le_div_of_nonneg_right hA hS.le
  linarith [add_le_add k₁ k₂]

/-! ### The induction on `d` -/

/-- `H_d(c, t) = ∑_{h < 10^d, h ≡ c (5^d)} W_d(h, t)`. -/
noncomputable def Hsum (d c : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ (range (10 ^ d)).filter (fun h => h ≡ c [MOD 5 ^ d]), Wt d h t

lemma Wt_one (h : ℕ) (t : ℝ) : Wt 1 h t = Kf ((h + t) / 10) / 10 := by
  simp [Wt]

/-- `H_d(c, t) ≤ 1.05^d`. -/
theorem Hsum_le (d : ℕ) : ∀ (c : ℕ) (t : ℝ), 0 ≤ t → t < 1 → Hsum d c t ≤ (105 / 100) ^ d := by
  induction d with
  | zero =>
    intro c t _ _
    unfold Hsum
    rw [show ((range (10 ^ 0)).filter (fun h => h ≡ c [MOD 5 ^ 0])) = {0} by
      ext h; simp [Nat.ModEq, Nat.mod_one]]
    simp [Wt_zero]
  | succ d ih =>
    intro c t ht0 ht1
    unfold Hsum
    rw [Finset.sum_filter, show d + 1 = 1 + d by ring, sum_range_ten_pow_add]
    -- for each lowest digit `h₀`, the upper part lies in one class modulo `5^d`
    have hinner : ∀ h₀ ∈ range (10 ^ 1), ∑ h' ∈ range (10 ^ d),
        (if h₀ + 10 ^ 1 * h' ≡ c [MOD 5 ^ (1 + d)] then Wt (1 + d) (h₀ + 10 ^ 1 * h') t else 0) ≤
          (if h₀ ≡ c [MOD 5] then Kf ((h₀ + t) / 10) / 10 else 0) * (105 / 100) ^ d := by
      intro h₀ hh₀
      rw [Finset.mem_range, pow_one] at hh₀
      have ht' := t_shift_mem (w := 1) (z₁ := h₀) (by simpa using hh₀) ht0 ht1
      simp only [pow_one] at ht'
      by_cases hne : ∃ hs0 < 10 ^ d, h₀ + 10 * hs0 ≡ c [MOD 5 ^ (1 + d)]
      · obtain ⟨hs, -, hhs⟩ := hne
        have h5 : h₀ ≡ c [MOD 5] := by
          have := hhs.of_dvd (pow_dvd_pow 5 (Nat.le_add_right 1 d))
          rw [pow_one] at this
          refine Nat.ModEq.trans ?_ this
          unfold Nat.ModEq
          rw [show h₀ + 10 * hs = h₀ + 5 * (2 * hs) by ring, Nat.add_mul_mod_self_left]
        rw [if_pos h5]
        calc ∑ h' ∈ range (10 ^ d), (if h₀ + 10 ^ 1 * h' ≡ c [MOD 5 ^ (1 + d)] then
              Wt (1 + d) (h₀ + 10 ^ 1 * h') t else 0)
            ≤ ∑ h' ∈ range (10 ^ d), (if h' ≡ hs [MOD 5 ^ d] then
              Kf ((h₀ + t) / 10) / 10 * Wt d h' ((h₀ + t) / 10) else 0) := by
              apply Finset.sum_le_sum
              intro h' _
              rw [pow_one]
              split_ifs with h1 h2
              · rw [show h₀ + 10 * h' = h₀ + 10 ^ 1 * h' by ring, Wt_add, Wt_one, pow_one]
              · exfalso; apply h2
                have e : 10 * h' + h₀ ≡ 10 * hs + h₀ [MOD 5 * 5 ^ d] := by
                  rw [← pow_succ', Nat.add_comm d 1]
                  rw [Nat.add_comm (10 * h'), Nat.add_comm (10 * hs)]
                  exact h1.trans hhs.symm
                have e2 := Nat.ModEq.add_right_cancel' _ e
                rw [show 10 * h' = 5 * (2 * h') by ring, show 10 * hs = 5 * (2 * hs) by ring] at e2
                have e3 := Nat.ModEq.mul_left_cancel' (by norm_num) e2
                exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left _ (by norm_num)) e3
              · exact mul_nonneg (div_nonneg (Kf_nonneg _) (by norm_num)) (Wt_nonneg _ _ _)
              · exact le_refl _
          _ = Kf ((h₀ + t) / 10) / 10 * Hsum d hs ((h₀ + t) / 10) := by
              rw [Hsum, Finset.mul_sum, Finset.sum_filter]
          _ ≤ Kf ((h₀ + t) / 10) / 10 * (105 / 100) ^ d :=
              mul_le_mul_of_nonneg_left (ih hs _ ht'.1 ht'.2) (div_nonneg (Kf_nonneg _) (by norm_num))
      · push Not at hne
        have : ∑ h' ∈ range (10 ^ d), (if h₀ + 10 ^ 1 * h' ≡ c [MOD 5 ^ (1 + d)] then
            Wt (1 + d) (h₀ + 10 ^ 1 * h') t else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro h' hh'
          rw [if_neg]
          rw [pow_one]
          exact hne h' (Finset.mem_range.1 hh')
        rw [this]
        split_ifs
        · exact mul_nonneg (div_nonneg (Kf_nonneg _) (by norm_num)) (by positivity)
        · simp
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.sum_mul, show (105 / 100 : ℝ) ^ (1 + d) = (105 / 100) * (105 / 100) ^ d by
      rw [pow_add, pow_one]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    -- the two digits `h₀ ≡ c (mod 5)`
    obtain ⟨m, hm⟩ : ∃ m, c % 5 = m := ⟨_, rfl⟩
    have hm5 : m < 5 := by rw [← hm]; exact Nat.mod_lt _ (by norm_num)
    have hsplit : ∑ h₀ ∈ range (10 ^ 1), (if h₀ ≡ c [MOD 5] then Kf ((h₀ + t) / 10) / 10 else 0) =
        (Kf ((m + t) / 10) + Kf ((m + 5 + t) / 10)) / 10 := by
      have hfilt : (range 10).filter (fun h₀ => h₀ ≡ c [MOD 5]) = {m, m + 5} := by
        rw [Finset.filter_congr (q := fun h₀ => h₀ % 5 = m)
          (fun h₀ _ => by rw [← hm]; exact Iff.rfl)]
        interval_cases m <;> decide
      rw [pow_one, ← Finset.sum_filter, hfilt, Finset.sum_pair (by omega)]
      push_cast
      ring
    rw [hsplit]
    have := Kf_pair_le hm5 ht0 ht1
    linarith

/-- **Certificate 3.** -/
theorem certH0 : CertH0 (105 / 100) := by
  intro d
  have := Hsum_le d 0 0 le_rfl (by norm_num)
  unfold Hsum at this
  refine le_of_eq_of_le ?_ this
  congr 1
  apply Finset.filter_congr
  intro w _
  rw [Nat.modEq_zero_iff_dvd]

end ZeroFreePowers
