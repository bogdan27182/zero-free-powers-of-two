import ZeroFreePowers.Sec6RunInd

/-!
# Corollary 6.7, part C: the factorial moments of the independent model

`runE J t m = ∑_{S} runInd J t S` over the `m`-subsets `S` of the starts `0, …, J - t` is the
`m`-th binomial moment `E C(V, m)` of the number `V` of starts, for independent uniform digits.
With `μ = J/10^t` and `Λ = (9/10) μ`:

* `runE_le`: `runE J t m ≤ Λ^m/m! + μ^m/J`;
* `runE_ge`: `runE J t m ≥ Λ^m/m! - μ^m (m(t+m) + t)/J`.
-/

namespace ZeroFreePowers

open Finset

/-- The `m`-th binomial moment of the number of starts, for independent uniform digits. -/
noncomputable def runE (J t m : ℕ) : ℝ :=
  ∑ S ∈ (range (J + 1 - t)).powersetCard m, runInd J t S

lemma starts_bound {J t : ℕ} {S : Finset ℕ} (hS : S ⊆ range (J + 1 - t)) : ∀ q ∈ S, q + t ≤ J := by
  intro q hq
  have := Finset.mem_range.1 (hS hq)
  omega

lemma runInd_le_pow {J t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ} (hS : ∀ q ∈ S, q + t ≤ J) :
    runInd J t S ≤ (1 / 10 : ℝ) ^ (t * S.card) := by
  by_cases hsp : Spread t S
  · rw [runInd_spread ht hS hsp]
    calc (1 / 10 : ℝ) ^ (t * S.card) * (9 / 10) ^ (S.erase 0).card
        ≤ (1 / 10 : ℝ) ^ (t * S.card) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      _ = _ := mul_one _
  · rw [runInd_eq_zero hS hsp]
    positivity

lemma singleton_spread (t : ℕ) {S : Finset ℕ} (hS : S.card ≤ 1) : Spread t S := by
  intro q hq q' hq' hlt
  have := Finset.card_le_one.1 hS q hq q' hq'
  omega

/-- The sum over the subsets avoiding `0`: spread ones contribute `x^m`. -/
lemma sum_avoid_zero {J t m : ℕ} (ht : 1 ≤ t) :
    ∑ S ∈ ((range (J + 1 - t)).erase 0).powersetCard m, runInd J t S =
      (((((range (J + 1 - t)).erase 0).powersetCard m).filter (Spread t)).card : ℝ) *
        ((1 / 10 : ℝ) ^ t * (9 / 10)) ^ m := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not _ (Spread t)]
  have h0 : ∑ S ∈ (((range (J + 1 - t)).erase 0).powersetCard m).filter (fun S => ¬ Spread t S),
      runInd J t S = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact runInd_eq_zero (starts_bound (hS.1.1.trans (Finset.erase_subset _ _))) hS.2
  rw [h0, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  have hS0 : (0 : ℕ) ∉ S := fun h => by
    have := hS.1.1 h
    simp at this
  rw [runInd_spread ht (starts_bound (hS.1.1.trans (Finset.erase_subset _ _))) hS.2,
    Finset.erase_eq_of_notMem hS0, hS.1.2, mul_pow, ← pow_mul]

/-- The subsets containing `0` are few. -/
lemma card_contain_zero_le (Q : Finset ℕ) (m : ℕ) (_hm : 1 ≤ m) :
    ((Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S)).card ≤ (Q.erase 0).card.choose (m - 1) := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun S => S.erase 0)
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hS.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hS.2, hS.1.2]
  · intro S hS S' hS' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hS hS'
    simp only at heq
    rw [← Finset.insert_erase hS.2, ← Finset.insert_erase hS'.2, heq]

lemma powersetCard_avoid (Q : Finset ℕ) (m : ℕ) :
    (Q.powersetCard m).filter (fun S => (0 : ℕ) ∉ S) = (Q.erase 0).powersetCard m := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun q hq => ⟨fun h => h3 (h ▸ hq), h1 hq⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun q hq => (h1 hq).2, h2⟩, fun h => (h1 h).1 rfl⟩

lemma card_erase_starts {J t : ℕ} (htJ : t ≤ J) : ((range (J + 1 - t)).erase 0).card = J - t := by
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
  omega

/-- **Upper bound for the factorial moments.** -/
lemma runE_le {J t m : ℕ} (ht : 1 ≤ t) (htJ : t ≤ J) (hJ : 1 ≤ J) :
    runE J t m ≤ ((9 / 10) * (J / 10 ^ t : ℝ)) ^ m / m.factorial + (J / 10 ^ t : ℝ) ^ m / J := by
  classical
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set Q := range (J + 1 - t) with hQ
  set x : ℝ := (1 / 10 : ℝ) ^ t * (9 / 10) with hx
  have hx0 : 0 ≤ x := by positivity
  have hn := card_erase_starts htJ
  have h10 : (0 : ℝ) < 10 ^ t := by positivity
  have hJx : (J - t : ℕ) * x ≤ (9 / 10) * (J / 10 ^ t : ℝ) := by
    have : ((J - t : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.sub_le J t
    calc ((J - t : ℕ) : ℝ) * x ≤ J * x := mul_le_mul_of_nonneg_right this hx0
      _ = (9 / 10) * (J / 10 ^ t : ℝ) := by rw [hx, one_div_pow]; ring
  unfold runE
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => (0 : ℕ) ∈ S), powersetCard_avoid,
    sum_avoid_zero ht]
  have hA : ((((Q.erase 0).powersetCard m).filter (Spread t)).card : ℝ) * x ^ m ≤
      ((9 / 10) * (J / 10 ^ t : ℝ)) ^ m / m.factorial := by
    have h1 : ((((Q.erase 0).powersetCard m).filter (Spread t)).card : ℝ) ≤ (J - t : ℕ) ^ m / m.factorial := by
      have h2 : (((Q.erase 0).powersetCard m).filter (Spread t)).card ≤ (J - t).choose m := by
        rw [← hn, ← Finset.card_powersetCard]
        exact Finset.card_filter_le _ _
      calc ((((Q.erase 0).powersetCard m).filter (Spread t)).card : ℝ) ≤ ((J - t).choose m : ℝ) := by
            exact_mod_cast h2
        _ ≤ _ := Nat.choose_le_pow_div m (J - t)
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc ((((Q.erase 0).powersetCard m).filter (Spread t)).card : ℝ) * x ^ m
        ≤ ((J - t : ℕ) : ℝ) ^ m / m.factorial * x ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (((J - t : ℕ) : ℝ) * x) ^ m / m.factorial := by rw [mul_pow]; ring
      _ ≤ ((9 / 10) * (J / 10 ^ t : ℝ)) ^ m / m.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJx m) hf.le
  have hB : ∑ S ∈ (Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S), runInd J t S ≤
      (J / 10 ^ t : ℝ) ^ m / J := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0
      rw [Finset.sum_eq_zero]
      · positivity
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero] at hS
        rw [hS.1.2] at hS
        simp at hS
    · calc ∑ S ∈ (Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S), runInd J t S
          ≤ ∑ _S ∈ (Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S), (1 / 10 : ℝ) ^ (t * m) := by
            apply Finset.sum_le_sum
            intro S hS
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
            have := runInd_le_pow ht (starts_bound hS.1.1)
            rwa [hS.1.2] at this
        _ = (((Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S)).card : ℝ) * (1 / 10) ^ (t * m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((J : ℝ) ^ (m - 1)) * (1 / 10) ^ (t * m) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h1 := card_contain_zero_le Q m hm1
            rw [hn] at h1
            calc (((Q.powersetCard m).filter (fun S => (0 : ℕ) ∈ S)).card : ℝ)
                ≤ ((J - t).choose (m - 1) : ℝ) := by exact_mod_cast h1
              _ ≤ ((J - t : ℕ) : ℝ) ^ (m - 1) / (m - 1).factorial := Nat.choose_le_pow_div _ _
              _ ≤ ((J - t : ℕ) : ℝ) ^ (m - 1) := div_le_self (by positivity)
                  (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
              _ ≤ (J : ℝ) ^ (m - 1) := pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast Nat.sub_le J t) _
        _ = (J / 10 ^ t : ℝ) ^ m / J := by
            obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
            have hJ0 : (J : ℝ) ≠ 0 := by positivity
            rw [Nat.add_sub_cancel, one_div_pow, pow_mul, div_pow, pow_succ (J : ℝ) k]
            field_simp
  linarith

/-- **Lower bound for the factorial moments.** -/
lemma runE_ge {J t m : ℕ} (ht : 1 ≤ t) (htm : t + m ≤ J) :
    ((9 / 10) * (J / 10 ^ t : ℝ)) ^ m / m.factorial -
        (J / 10 ^ t : ℝ) ^ m * (m * (t + m) + t) / J ≤ runE J t m := by
  classical
  have hJ : 1 ≤ J := by omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set Q := range (J + 1 - t) with hQ
  set x : ℝ := (1 / 10 : ℝ) ^ t * (9 / 10) with hx
  have hx0 : 0 ≤ x := by positivity
  have hn := card_erase_starts (show t ≤ J by omega)
  have h10 : (0 : ℝ) < 10 ^ t := by positivity
  set Λ := (9 / 10) * (J / 10 ^ t : ℝ) with hΛ
  set μ := (J / 10 ^ t : ℝ) with hμ
  have hΛx : Λ = J * x := by rw [hΛ, hμ, hx, one_div_pow]; field_simp
  have hΛμ : Λ ≤ μ := by rw [hΛ]; nlinarith [show 0 ≤ μ by positivity]
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the lower bound by the subsets avoiding `0`
  have hlow : (((Q.erase 0).powersetCard m).filter (Spread t)).card * x ^ m ≤ runE J t m := by
    rw [← sum_avoid_zero ht]
    unfold runE
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.powersetCard_mono (Finset.erase_subset _ _)
    · intro S _ _
      exact runInd_nonneg _ _ _
  -- the spread subsets
  have hspread : ((J - t).choose m : ℝ) -
      ((J - t : ℕ) : ℝ) * t * ((J - t).choose (m - 2) : ℝ) * (if 2 ≤ m then 1 else 0) ≤
      (((Q.erase 0).powersetCard m).filter (Spread t)).card := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Q.erase 0).powersetCard m)
      (Spread t)
    rw [Finset.card_powersetCard, hn] at htot
    split_ifs with hm2
    · have hns := card_not_spread_le (Q.erase 0) t m
      rw [hn] at hns
      have h1 : (((Q.erase 0).powersetCard m).filter (fun S => ¬ Spread t S)).card ≤
          (J - t) * t * (J - t).choose (m - 2) := hns
      have h2 : ((J - t).choose m : ℝ) = (((Q.erase 0).powersetCard m).filter (Spread t)).card +
          (((Q.erase 0).powersetCard m).filter (fun S => ¬ Spread t S)).card := by
        exact_mod_cast htot.symm
      have h3 : ((((Q.erase 0).powersetCard m).filter (fun S => ¬ Spread t S)).card : ℝ) ≤
          ((J - t : ℕ) : ℝ) * t * ((J - t).choose (m - 2) : ℝ) := by exact_mod_cast h1
      linarith
    · have h0 : ((Q.erase 0).powersetCard m).filter (fun S => ¬ Spread t S) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro S hS hns
        rw [Finset.mem_powersetCard] at hS
        exact hns (singleton_spread t (by omega))
      rw [h0, Finset.card_empty, add_zero] at htot
      rw [htot]
      simp
  -- the binomial bounds
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hchoose : (((J - t) + 1 - m : ℕ) : ℝ) ^ m / m.factorial ≤ ((J - t).choose m : ℝ) :=
    Nat.pow_le_choose m (J - t)
  have hbern : Λ ^ m * (1 - m * ((t + m : ℝ) / J)) ≤ ((((J - t) + 1 - m : ℕ) : ℝ) * x) ^ m := by
    have hge : (J : ℝ) * (1 - (t + m : ℝ) / J) ≤ (((J - t) + 1 - m : ℕ) : ℝ) := by
      have : ((J - t) + 1 - m : ℕ) = J + 1 - t - m := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      field_simp
      linarith
    have hb := one_add_mul_le_pow (a := -((t + m : ℝ) / J)) (by
      have : (t + m : ℝ) / J ≤ 1 := by
        rw [div_le_one hJr]
        exact_mod_cast htm
      linarith) m
    have hpos : 0 ≤ 1 - (t + m : ℝ) / J := by
      have : (t + m : ℝ) / J ≤ 1 := by
        rw [div_le_one hJr]
        exact_mod_cast htm
      linarith
    calc Λ ^ m * (1 - m * ((t + m : ℝ) / J)) = Λ ^ m * (1 + m * -((t + m : ℝ) / J)) := by ring
      _ ≤ Λ ^ m * (1 + -((t + m : ℝ) / J)) ^ m := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((J : ℝ) * (1 - (t + m : ℝ) / J) * x) ^ m := by
          rw [hΛx, ← mul_pow]
          congr 1
          ring
      _ ≤ ((((J - t) + 1 - m : ℕ) : ℝ) * x) ^ m :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hge hx0) m
  -- the term from the non-spread subsets
  have hns_term : ((J - t : ℕ) : ℝ) * t * ((J - t).choose (m - 2) : ℝ) * (if 2 ≤ m then 1 else 0) * x ^ m ≤
      μ ^ m * t / J := by
    split_ifs with hm2
    · have hc : ((J - t).choose (m - 2) : ℝ) ≤ ((J - t : ℕ) : ℝ) ^ (m - 2) := by
        calc ((J - t).choose (m - 2) : ℝ) ≤ ((J - t : ℕ) : ℝ) ^ (m - 2) / (m - 2).factorial :=
              Nat.choose_le_pow_div _ _
          _ ≤ ((J - t : ℕ) : ℝ) ^ (m - 2) := div_le_self (by positivity)
              (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
      have hJt : ((J - t : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.sub_le J t
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [Nat.add_sub_cancel] at hc ⊢
      have hxμ : (J : ℝ) * x ≤ μ := by rw [← hΛx]; exact hΛμ
      have hxle : x ≤ μ / J := by rw [le_div_iff₀ hJr]; linarith
      calc ((J - t : ℕ) : ℝ) * t * ((J - t).choose k : ℝ) * 1 * x ^ (k + 2)
          ≤ (J : ℝ) * t * (J : ℝ) ^ k * x ^ (k + 2) := by
            rw [mul_one]
            gcongr
            exact hc.trans (pow_le_pow_left₀ (by positivity) hJt k)
        _ = t * (J * x) ^ (k + 1) * x := by ring
        _ ≤ t * μ ^ (k + 1) * (μ / J) := by gcongr
        _ = μ ^ (k + 2) * t / J := by ring
    · simp only [mul_zero, zero_mul]
      positivity
  -- combine
  have hmain : Λ ^ m / m.factorial - μ ^ m * (m * (t + m)) / J ≤
      ((J - t).choose m : ℝ) * x ^ m := by
    have h1 : Λ ^ m / m.factorial * (1 - m * ((t + m : ℝ) / J)) ≤ ((J - t).choose m : ℝ) * x ^ m := by
      calc Λ ^ m / m.factorial * (1 - m * ((t + m : ℝ) / J))
          = Λ ^ m * (1 - m * ((t + m : ℝ) / J)) / m.factorial := by ring
        _ ≤ ((((J - t) + 1 - m : ℕ) : ℝ) * x) ^ m / m.factorial :=
            div_le_div_of_nonneg_right hbern hf.le
        _ = (((J - t) + 1 - m : ℕ) : ℝ) ^ m / m.factorial * x ^ m := by rw [mul_pow]; ring
        _ ≤ ((J - t).choose m : ℝ) * x ^ m := mul_le_mul_of_nonneg_right hchoose (by positivity)
    have h2 : Λ ^ m / m.factorial * (m * ((t + m : ℝ) / J)) ≤ μ ^ m * (m * (t + m)) / J := by
      have hΛm : Λ ^ m / m.factorial ≤ μ ^ m := by
        calc Λ ^ m / m.factorial ≤ Λ ^ m := div_le_self (by positivity)
              (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
          _ ≤ μ ^ m := pow_le_pow_left₀ hΛ0 hΛμ m
      calc Λ ^ m / m.factorial * (m * ((t + m : ℝ) / J)) ≤ μ ^ m * (m * ((t + m : ℝ) / J)) :=
            mul_le_mul_of_nonneg_right hΛm (by positivity)
        _ = μ ^ m * (m * (t + m)) / J := by ring
    nlinarith
  have hsx := mul_le_mul_of_nonneg_right hspread (pow_nonneg hx0 m)
  have : (((J - t).choose m : ℝ) -
      ((J - t : ℕ) : ℝ) * t * ((J - t).choose (m - 2) : ℝ) * (if 2 ≤ m then 1 else 0)) * x ^ m =
      ((J - t).choose m : ℝ) * x ^ m -
        ((J - t : ℕ) : ℝ) * t * ((J - t).choose (m - 2) : ℝ) * (if 2 ≤ m then 1 else 0) * x ^ m := by
    ring
  have hfin : Λ ^ m / m.factorial - μ ^ m * (m * (t + m) + t) / J =
      (Λ ^ m / m.factorial - μ ^ m * (m * (t + m)) / J) - μ ^ m * t / J := by ring
  rw [hfin]
  linarith

end ZeroFreePowers
