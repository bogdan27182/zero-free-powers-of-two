import ZeroFreePowers.PatternFib

/-!
# Affine sums and the continuation lemma with prescribed zeros

* `FaffP pa pz m v α β t`: the affine sums of Certificate 4, with the words `a` in `pw pa m` and
  the frequency weights `WtP pz m`.
* `FaffP_add`: concatenation, `F_(w+m) ≤ F_w · sup F_m` (the supremum over the entering
  parameters); `FaffP_le` (**Certificate 4 with prescribed zeros**):
  `F_m ≤ (100 C)^(c+1) η^m`, `c` the number of positions marked in `pa` or `pz`.
* `MstarP`, `MstarP_extend` (**Lemma 2.4 with prescribed zeros**) and `MstarP_le`
  (**Corollary 2.5 from width one**): `M*_r ≤ 51200 (1+r)^9 (100 C)^c η^r`.
-/

namespace ZeroFreePowers

open Finset

/-- The affine sums with prescribed zeros. -/
noncomputable def FaffP (pa pz : ℕ → Bool) (m : ℕ) (v α β : ℤ) (t : ℝ) : ℝ :=
  ∑ a ∈ (pw pa m).filter (fun a : ℕ => (a : ℤ) ≡ v [ZMOD 2 ^ m]),
    ∑ z ∈ (range (10 ^ m)).filter (fun z : ℕ => (z : ℤ) ≡ α - β * a [ZMOD 5 ^ m]), WtP pz m z t

lemma FaffP_nonneg (pa pz : ℕ → Bool) (m : ℕ) (v α β : ℤ) (t : ℝ) : 0 ≤ FaffP pa pz m v α β t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => WtP_nonneg _ _ _ _

lemma FaffP_eq_Faff {pa pz : ℕ → Bool} {m : ℕ} (ha : ∀ i < m, pa i = false)
    (hz : ∀ i < m, pz i = false) (v α β : ℤ) (t : ℝ) : FaffP pa pz m v α β t = Faff m v α β t := by
  unfold FaffP Faff
  rw [pw_eq_zfw ha]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  exact WtP_eq_Wt hz z t

lemma card_pw_one_le (p : ℕ → Bool) : (pw p 1).card ≤ 10 := by
  unfold pw
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma FaffP_one_le (pa pz : ℕ → Bool) (v α β : ℤ) (t : ℝ) : FaffP pa pz 1 v α β t ≤ 100 := by
  unfold FaffP
  set F := (pw pa 1).filter (fun a : ℕ => (a : ℤ) ≡ v [ZMOD 2 ^ 1])
  calc ∑ a ∈ F, ∑ z ∈ (range (10 ^ 1)).filter (fun z : ℕ => (z : ℤ) ≡ α - β * a [ZMOD 5 ^ 1]),
        WtP pz 1 z t ≤ ∑ a ∈ F, ∑ z ∈ range (10 ^ 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => WtP_nonneg _ _ _ _)).trans ?_
        exact Finset.sum_le_sum fun z _ => WtP_le_one _ _ _ _
    _ = (F.card : ℝ) * 10 := by simp
    _ ≤ 100 := by
        have : F.card ≤ 10 := (Finset.card_filter_le _ _).trans (card_pw_one_le pa)
        have : (F.card : ℝ) ≤ 10 := by exact_mod_cast this
        linarith

/-- **Concatenation of affine sums.** -/
theorem FaffP_add (pa pz : ℕ → Bool) (w m : ℕ) {B : ℝ}
    (hB : ∀ v α β : ℤ, ∀ t : ℝ, ¬ (5 : ℤ) ∣ β → 0 ≤ t → t < 1 →
      FaffP (psh pa w) (psh pz w) m v α β t ≤ B)
    (v α β : ℤ) (t : ℝ) (hβ : ¬ (5 : ℤ) ∣ β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    FaffP pa pz (w + m) v α β t ≤ FaffP pa pz w v α β t * B := by
  classical
  unfold FaffP
  rw [Finset.sum_filter, sum_pw_add, Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a₁ _
  obtain ⟨V, hV⟩ := two_split w m a₁ v
  by_cases h1 : (a₁ : ℤ) ≡ v [ZMOD 2 ^ w]
  · rw [if_pos h1]
    choose A hA using fun z₁ : ℕ => five_split w m α β a₁ z₁
    calc ∑ a₂ ∈ pw (psh pa w) m, (if ((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (w + m)] then
          ∑ z ∈ (range (10 ^ (w + m))).filter (fun z : ℕ =>
            (z : ℤ) ≡ α - β * ((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) [ZMOD 5 ^ (w + m)]),
              WtP pz (w + m) z t else 0)
        = ∑ a₂ ∈ pw (psh pa w) m, if (a₂ : ℤ) ≡ V [ZMOD 2 ^ m] then
            ∑ z₁ ∈ range (10 ^ w), (if (z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w] then
              WtP pz w z₁ t * ∑ z₂ ∈ (range (10 ^ m)).filter (fun z₂ : ℕ =>
                (z₂ : ℤ) ≡ A z₁ - β * a₂ [ZMOD 5 ^ m]), WtP (psh pz w) m z₂ ((z₁ + t) / 10 ^ w)
              else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro a₂ _
          have hc : (((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (w + m)]) ↔
              (a₂ : ℤ) ≡ V [ZMOD 2 ^ m] := by
            rw [hV]; exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
          refine if_congr hc ?_ rfl
          rw [Finset.sum_filter, sum_range_ten_pow_add]
          apply Finset.sum_congr rfl
          intro z₁ _
          by_cases hz : (z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w]
          · rw [if_pos hz, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro z₂ _
            rw [WtP_add]
            exact if_congr (by rw [hA]; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩) rfl rfl
          · rw [if_neg hz]
            apply Finset.sum_eq_zero
            intro z₂ _
            rw [if_neg]
            rw [hA]
            exact fun h => hz h.1
      _ = ∑ z₁ ∈ range (10 ^ w), if (z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w] then
            WtP pz w z₁ t * FaffP (psh pa w) (psh pz w) m V (A z₁) β ((z₁ + t) / 10 ^ w)
            else 0 := by
          rw [← Finset.sum_filter, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z₁ _
          by_cases hz : (z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w]
          · simp only [if_pos hz]
            unfold FaffP
            rw [Finset.mul_sum]
          · simp only [if_neg hz, Finset.sum_const_zero]
      _ ≤ ∑ z₁ ∈ range (10 ^ w), if (z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w] then
            WtP pz w z₁ t * B else 0 := by
          apply Finset.sum_le_sum
          intro z₁ hz₁
          split_ifs
          · apply mul_le_mul_of_nonneg_left _ (WtP_nonneg _ _ _ _)
            have ht := t_shift_mem (Finset.mem_range.1 hz₁) ht0 ht1
            exact hB _ _ _ _ hβ ht.1 ht.2
          · exact le_refl _
      _ = (∑ z ∈ (range (10 ^ w)).filter (fun z : ℕ => (z : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w]),
            WtP pz w z t) * B := by
          rw [Finset.sum_filter, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z₁ _
          split_ifs <;> simp
  · rw [if_neg h1, zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro a₂ _
    rw [if_neg]
    rw [hV]
    exact fun h => h1 h.1

/-- **Certificate 4 with prescribed zeros.** -/
theorem FaffP_le {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hη : 1 ≤ η) (m : ℕ)
    (pa pz : ℕ → Bool) (v α β : ℤ) (t : ℝ) (hβ : ¬ (5 : ℤ) ∣ β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    FaffP pa pz m v α β t ≤ (100 * C) ^ (cnt (fun i => pa i || pz i) m + 1) * η ^ m := by
  have key := pattern_induction (α := Bool × Bool) (fun x => x.1 || x.2)
    (fun q m B => 0 ≤ B ∧ ∀ v α β : ℤ, ∀ t : ℝ, ¬ (5 : ℤ) ∣ β → 0 ≤ t → t < 1 →
      FaffP (fun i => (q i).1) (fun i => (q i).2) m v α β t ≤ B)
    (C₀ := C) (C₁ := 100) (μ := η) hC (by norm_num) hη
    (fun q m B B' h hB => ⟨h.1.trans hB, fun v α β t h1 h2 h3 => (h.2 v α β t h1 h2 h3).trans hB⟩)
    (fun q m h => ⟨by positivity, fun v α β t hβ ht0 ht1 => by
      have hq : ∀ i < m, (q i).1 = false ∧ (q i).2 = false := fun i hi => by
        have := h i hi
        simpa using this
      rw [FaffP_eq_Faff (fun i hi => (hq i hi).1) (fun i hi => (hq i hi).2)]
      exact hA m v α β t hβ ht0 ht1⟩)
    (fun q => ⟨by norm_num, fun v α β t _ _ _ => FaffP_one_le _ _ _ _ _ _⟩)
    (fun q w m B₁ B₂ h₁ h₂ hB₁ hB₂ => ⟨mul_nonneg h₁ h₂, fun v α β t hβ ht0 ht1 =>
      (FaffP_add (fun i => (q i).1) (fun i => (q i).2) w m hB₂.2 v α β t hβ ht0 ht1).trans
        (mul_le_mul_of_nonneg_right (hB₁.2 v α β t hβ ht0 ht1) h₂)⟩) m (fun i => (pa i, pz i))
  rw [mul_comm C 100] at key
  exact key.2 v α β t hβ ht0 ht1

/-! ### The continuation lemma -/

/-- `M*_r(u, c, t)` with prescribed zeros: words `a` in `𝒮_r` along `pa`, weights along `pz`. -/
noncomputable def MstarP (pa pz : ℕ → Bool) (r u c : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ SwP pa r, ∑ z ∈ (range (10 ^ r)).filter (fun z => (z + c) * a ≡ u [MOD 5 ^ r]),
    WtP pz r z t

lemma MstarP_nonneg (pa pz : ℕ → Bool) (r u c : ℕ) (t : ℝ) : 0 ≤ MstarP pa pz r u c t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => WtP_nonneg _ _ _ _

lemma MstarP_congr (pa pz : ℕ → Bool) (r u c : ℕ) (t : ℝ) :
    MstarP pa pz r u c t = MstarP pa pz r (u % 5 ^ r) c t := by
  unfold MstarP
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.filter_congr
  intro z _
  exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm, fun h => h.trans (Nat.mod_modEq _ _)⟩

/-- **Lemma 2.4 with prescribed zeros.** -/
theorem MstarP_extend (pa pz : ℕ → Bool) (hpa : pa 0 = false) {w m u c : ℕ} (hw : 1 ≤ w)
    (hmw : m ≤ w) (hu : ¬ 5 ∣ u) {B : ℝ}
    (hB : ∀ v α β : ℤ, ∀ t : ℝ, ¬ (5 : ℤ) ∣ β → 0 ≤ t → t < 1 →
      FaffP (psh pa w) (psh pz w) m v α β t ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    MstarP pa pz (w + m) u c t ≤ B * MstarP pa pz w u c t := by
  unfold MstarP
  rw [sum_SwP_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a₁ ha₁
  have ha5 := not_five_dvd_of_mem_SwP hpa hw ha₁
  have hexp : ∀ a₂ : ℕ, ∑ z ∈ (range (10 ^ (w + m))).filter
      (fun z => (z + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)]), WtP pz (w + m) z t =
      ∑ z₁ ∈ range (10 ^ w), ∑ z₂ ∈ range (10 ^ m),
        if (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)] then
          WtP pz w z₁ t * WtP (psh pz w) m z₂ ((z₁ + t) / 10 ^ w) else 0 := by
    intro a₂
    rw [Finset.sum_filter, sum_range_ten_pow_add]
    apply Finset.sum_congr rfl
    intro z₁ _
    apply Finset.sum_congr rfl
    intro z₂ _
    rw [WtP_add]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z₁ hz₁
  rw [Finset.mem_range] at hz₁
  obtain ⟨ht0', ht1'⟩ := t_shift_mem hz₁ ht0 ht1
  split_ifs with hlow
  · obtain ⟨α, β, hβ, hcongr⟩ := extend_congr hmw hu ha5 hlow
    have hF := hB (kappa w m a₁) α β ((z₁ + t) / 10 ^ w) hβ ht0' ht1'
    calc ∑ a₂ ∈ (pw (psh pa w) m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]),
          ∑ z₂ ∈ range (10 ^ m), (if (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u
            [MOD 5 ^ (w + m)] then WtP pz w z₁ t * WtP (psh pz w) m z₂ ((z₁ + t) / 10 ^ w) else 0)
        ≤ ∑ a₂ ∈ (pw (psh pa w) m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]),
            WtP pz w z₁ t * ∑ z₂ ∈ (range (10 ^ m)).filter
              (fun z₂ : ℕ => (z₂ : ℤ) ≡ α - β * a₂ [ZMOD 5 ^ m]),
                WtP (psh pz w) m z₂ ((z₁ + t) / 10 ^ w) := by
          apply Finset.sum_le_sum
          intro a₂ _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_le_sum
          intro z₂ _
          split_ifs with h1 h2
          · exact le_refl _
          · exact absurd (hcongr a₂ z₂ h1) h2
          · exact mul_nonneg (WtP_nonneg _ _ _ _) (WtP_nonneg _ _ _ _)
          · exact le_refl _
      _ = WtP pz w z₁ t * FaffP (psh pa w) (psh pz w) m (kappa w m a₁) α β ((z₁ + t) / 10 ^ w) := by
          rw [FaffP, Finset.mul_sum]
      _ ≤ WtP pz w z₁ t * B := mul_le_mul_of_nonneg_left hF (WtP_nonneg _ _ _ _)
      _ = B * WtP pz w z₁ t := by ring
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro a₂ _
    apply Finset.sum_eq_zero
    intro z₂ _
    rw [if_neg]
    exact fun h => hlow (low_of_cond h)

lemma MstarP_zero (pa pz : ℕ → Bool) (u c : ℕ) (t : ℝ) : MstarP pa pz 0 u c t = 1 := by
  unfold MstarP
  rw [show SwP pa 0 = {0} by ext a; simp [SwP, mem_pw]]
  simp [Nat.ModEq, WtP_zero, Nat.mod_one]

lemma MstarP_one_le (pa pz : ℕ → Bool) (u c : ℕ) (t : ℝ) : MstarP pa pz 1 u c t ≤ 100 := by
  unfold MstarP
  have hcard : (SwP pa 1).card ≤ 10 :=
    (Finset.card_filter_le _ _).trans (card_pw_one_le pa)
  calc ∑ a ∈ SwP pa 1, ∑ z ∈ (range (10 ^ 1)).filter (fun z => (z + c) * a ≡ u [MOD 5 ^ 1]),
        WtP pz 1 z t ≤ ∑ a ∈ SwP pa 1, ∑ z ∈ range (10 ^ 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => WtP_nonneg _ _ _ _)).trans ?_
        exact Finset.sum_le_sum fun z _ => WtP_le_one _ _ _ _
    _ = ((SwP pa 1).card : ℝ) * 10 := by simp
    _ ≤ 100 := by
        have : ((SwP pa 1).card : ℝ) ≤ 10 := by exact_mod_cast hcard
        linarith

/-- Iterated continuation, with the marked positions counted window by window. -/
lemma MstarP_extend_pow {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hη : 1 ≤ η)
    (pa pz : ℕ → Bool) (hpa : pa 0 = false) {u c : ℕ} (hu : ¬ 5 ∣ u) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∀ n r b : ℕ, 1 ≤ b → b ≤ r → r ≤ 2 ^ n * b →
      MstarP pa pz r u c t ≤ (100 * C) ^ n *
        (100 * C) ^ cnt (psh (fun i => pa i || pz i) b) (r - b) * η ^ (r - b) *
          MstarP pa pz b u c t := by
  set orp : ℕ → Bool := fun i => pa i || pz i with horp
  have hK : 1 ≤ 100 * C := by linarith
  intro n
  induction n with
  | zero =>
    intro r b _ hbr hr
    have : r = b := by simp at hr; omega
    subst this
    simp [cntB_zero]
  | succ n ih =>
    intro r b hb hbr hr
    by_cases hsmall : r ≤ 2 ^ n * b
    · calc MstarP pa pz r u c t
          ≤ (100 * C) ^ n * (100 * C) ^ cnt (psh orp b) (r - b) * η ^ (r - b) *
              MstarP pa pz b u c t := ih r b hb hbr hsmall
        _ ≤ (100 * C) ^ (n + 1) * (100 * C) ^ cnt (psh orp b) (r - b) * η ^ (r - b) *
              MstarP pa pz b u c t := by
          apply mul_le_mul_of_nonneg_right _ (MstarP_nonneg _ _ _ _ _ _)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ hK (by omega)
    · set r' := max b (r - r / 2) with hr'
      have hr'b : b ≤ r' := le_max_left _ _
      have hr'r : r' ≤ r := max_le hbr (by omega)
      have hr'2 : r' ≤ 2 ^ n * b := by
        have h1 : b ≤ 2 ^ n * b := Nat.le_mul_of_pos_left b (by positivity)
        have h2 : r - r / 2 ≤ 2 ^ n * b := by
          rw [pow_succ] at hr
          have : r ≤ 2 * (2 ^ n * b) := by linarith [hr]
          omega
        exact max_le h1 h2
      have hstep := MstarP_extend pa pz hpa (u := u) (c := c) (w := r') (m := r - r')
        (by omega) (by omega) hu
        (fun v α β t' hβ h0 h1 => FaffP_le hA hC hη (r - r') (psh pa r') (psh pz r') v α β t' hβ h0 h1)
        ht0 ht1
      rw [show r' + (r - r') = r by omega] at hstep
      have hih := ih r' b hb hr'b hr'2
      have hc : cnt (psh orp b) (r - b) =
          cnt (psh orp b) (r' - b) + cnt (fun i => psh pa r' i || psh pz r' i) (r - r') := by
        rw [show r - b = (r' - b) + (r - r') by omega]
        unfold cnt
        rw [cntB_add, psh_psh, show b + (r' - b) = r' by omega]
        rfl
      rw [hc]
      set c₁ := cnt (psh orp b) (r' - b)
      set c₂ := cnt (fun i => psh pa r' i || psh pz r' i) (r - r')
      have hM0 := MstarP_nonneg pa pz b u c t
      calc MstarP pa pz r u c t
          ≤ (100 * C) ^ (c₂ + 1) * η ^ (r - r') * MstarP pa pz r' u c t := hstep
        _ ≤ (100 * C) ^ (c₂ + 1) * η ^ (r - r') *
              ((100 * C) ^ n * (100 * C) ^ c₁ * η ^ (r' - b) * MstarP pa pz b u c t) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (100 * C) ^ (n + 1) * (100 * C) ^ (c₁ + c₂) * η ^ (r - b) *
              MstarP pa pz b u c t := by
            rw [show r - b = (r - r') + (r' - b) by omega, pow_add η, pow_add (100 * C) c₁ c₂,
              pow_succ, pow_succ]
            ring

/-- **Corollary 2.5 from width one, with prescribed zeros.** -/
theorem MstarP_le {C η : ℝ} (hA : CertAffine C η) (hC : 1 ≤ C) (hC5 : C ≤ 512 / 100)
    (hη : 1 ≤ η) (pa pz : ℕ → Bool) (hpa : pa 0 = false) (r u c : ℕ) (hu : ¬ 5 ∣ u)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    MstarP pa pz r u c t ≤ 51200 * (1 + r) ^ 9 * (100 * C) ^ cnt (fun i => pa i || pz i) r *
      η ^ r := by
  set orp : ℕ → Bool := fun i => pa i || pz i with horp
  have hK : 1 ≤ 100 * C := by linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [MstarP_zero]
    have : 1 ≤ (100 * C) ^ cnt orp 0 := one_le_pow₀ hK
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one, pow_zero]
    nlinarith
  set n := Nat.log 2 r + 1 with hn
  have h2n : r < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) r
  have h2n' : 2 ^ n ≤ 2 * r := by
    rw [hn, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hKn : (100 * C) ^ n ≤ 512 * (1 + r) ^ 9 := by
    calc (100 * C) ^ n ≤ 512 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = ((2 : ℝ) ^ n) ^ 9 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * r : ℝ) ^ 9 := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast h2n'
      _ ≤ 512 * (1 + r) ^ 9 := by
          have : (2 * r : ℝ) ^ 9 = 512 * (r : ℝ) ^ 9 := by ring
          rw [this]
          have : (r : ℝ) ^ 9 ≤ (1 + r) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
          linarith
  have h1 := MstarP_extend_pow hA hC hη pa pz hpa (c := c) hu ht0 ht1 n r 1 le_rfl (by omega)
    (by rw [mul_one]; exact h2n.le)
  have hcnt : cnt (psh orp 1) (r - 1) ≤ cnt orp r := by
    have := cnt_psh_le orp 1 (r - 1)
    rwa [show 1 + (r - 1) = r by omega] at this
  have hM1 := MstarP_one_le pa pz u c t
  have hM1' := MstarP_nonneg pa pz 1 u c t
  calc MstarP pa pz r u c t
      ≤ (100 * C) ^ n * (100 * C) ^ cnt (psh orp 1) (r - 1) * η ^ (r - 1) *
          MstarP pa pz 1 u c t := h1
    _ ≤ (512 * (1 + r) ^ 9) * (100 * C) ^ cnt orp r * η ^ r * 100 := by
        apply mul_le_mul _ hM1 hM1' (by positivity)
        apply mul_le_mul _ (pow_le_pow_right₀ hη (by omega)) (by positivity) (by positivity)
        exact mul_le_mul hKn (pow_le_pow_right₀ hK hcnt) (by positivity) (by positivity)
    _ = 51200 * (1 + r) ^ 9 * (100 * C) ^ cnt orp r * η ^ r := by ring

end ZeroFreePowers
