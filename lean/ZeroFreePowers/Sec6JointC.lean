import ZeroFreePowers.Sec6JointB

/-!
# Theorem 6.5, part D: the frequencies along a progression

* `abs_MK_le`: `|M_K| ≤ r H 10^J` for positions in `[J, 2J)`.
* `expsum_MK`: if `(r H 10^J)² < 5^(3J)`, every nonzero frequency `M_K` has `5`-adic valuation
  `v < 3J/2`, so `γ = 2J - v ∈ [J/2, 2J]` and the exponential sum bound of Lemma 6.4 applies.
* `card_unsafe_sample`: along the progression, `xᵢ` is unsafe for at most
  `M · 6D/Qᵢ + 4 Disc` of the terms.
-/

namespace ZeroFreePowers

open Finset

lemma abs_MK_le {r J H : ℕ} (p : Fin r → ℕ) (hp : ∀ i, J ≤ p i ∧ p i < 2 * J)
    {K : Fin r → ℕ × ℕ} (hK : K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H)) :
    |MK J p K| ≤ r * H * 10 ^ J := by
  unfold MK
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (univ : Finset (Fin r)),
      |(((K i).1 : ℤ) - (K i).2) * 10 ^ (2 * J - p i - 1)| ≤ H * 10 ^ J := by
    intro i _
    have hKi := Fintype.mem_piFinset.1 hK i
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hKi
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 10 ^ (2 * J - p i - 1))]
    have h1 : |((K i).1 : ℤ) - (K i).2| ≤ H := by rw [abs_le]; omega
    have h2 : (10 : ℤ) ^ (2 * J - p i - 1) ≤ 10 ^ J :=
      pow_le_pow_right₀ (by norm_num) (by have := hp i; omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

/-- **The exponential sums at the frequencies `M_K`.** -/
lemma expsum_MK {r J H P M n₀ : ℕ} {β : ℝ} (p : Fin r → ℕ) (hp : ∀ i, J ≤ p i ∧ p i < 2 * J)
    (hn₀ : 2 * J ≤ n₀) (hM : 0 < M) (hbig : ((r * H * 10 ^ J : ℕ) : ℤ) ^ 2 < 5 ^ (3 * J))
    (hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    ∀ K ∈ Fintype.piFinset (fun _ : Fin r => range H ×ˢ range H), MK J p K ≠ 0 →
      ‖(1 / M : ℂ) * ∑ h ∈ range M,
        ex ((MK J p K * (2 ^ (n₀ + P * h - 2 * J) : ℕ) : ℤ) / 5 ^ (2 * J))‖ ≤ β := by
  intro K hK hm0
  set m := MK J p K with hm
  have hmabs := abs_MK_le p hp hK
  rw [← hm] at hmabs
  obtain ⟨v, n', hn'5, hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm0) 5
    (by norm_num)
  have hn'0 : 0 < n' := Nat.pos_of_ne_zero (fun h => by simp [h] at hmn; exact hm0 hmn)
  have hv : 2 * v < 3 * J := by
    have h1 : 5 ^ v ≤ m.natAbs := by rw [hmn]; exact Nat.le_mul_of_pos_right _ hn'0
    have h2 : (m.natAbs : ℤ) ≤ ((r * H * 10 ^ J : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hmabs
    have h3 : ((5 ^ v : ℕ) : ℤ) ^ 2 < 5 ^ (3 * J) := by
      have : ((5 ^ v : ℕ) : ℤ) ≤ ((r * H * 10 ^ J : ℕ) : ℤ) := by
        have := (Nat.cast_le (α := ℤ)).2 h1; linarith
      calc ((5 ^ v : ℕ) : ℤ) ^ 2 ≤ ((r * H * 10 ^ J : ℕ) : ℤ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ < _ := hbig
    have h4 : (5 : ℤ) ^ (2 * v) < 5 ^ (3 * J) := by
      rw [pow_mul']; push_cast at h3; rwa [← pow_mul, mul_comm] at h3 ⊢
    by_contra hc
    push Not at hc
    have : (5 : ℤ) ^ (3 * J) ≤ 5 ^ (2 * v) := pow_le_pow_right₀ (by norm_num) hc
    linarith
  set γ := 2 * J - v with hγ
  have hγ1 : J ≤ 2 * γ := by omega
  have hγ2 : γ ≤ 2 * J := by omega
  set u := n' * 2 ^ (n₀ - 2 * J) with hu
  have hu5 : ¬ 5 ∣ u := by
    intro h5
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h5 with h | h
    · exact hn'5 h
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h; omega
  have hb := hexp γ u hγ1 hγ2 hu5
  -- the terms
  have hsign : m = 5 ^ v * n' ∨ m = -(5 ^ v * n') := by
    have : (m.natAbs : ℤ) = 5 ^ v * n' := by rw [hmn]; push_cast; ring
    rcases Int.natAbs_eq m with h | h
    · left; rw [h, this]
    · right; rw [h, this]
  have hterm : ∀ h : ℕ, ((m * (2 ^ (n₀ + P * h - 2 * J) : ℕ) : ℤ) : ℝ) / 5 ^ (2 * J) =
      (if m = 5 ^ v * n' then (1 : ℝ) else -1) * (((u * (2 ^ P) ^ h : ℕ) : ℝ) / 5 ^ γ) := by
    intro h
    have e1 : (2 : ℝ) ^ (n₀ + P * h - 2 * J) = 2 ^ (n₀ - 2 * J) * (2 ^ P) ^ h := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have e2 : (5 : ℝ) ^ (2 * J) = 5 ^ v * 5 ^ γ := by rw [← pow_add]; congr 1; omega
    rcases hsign with hs | hs
    · rw [if_pos hs, hs, one_mul, hu]
      push_cast
      rw [e1, e2]
      field_simp
    · have hne : ¬ m = 5 ^ v * n' := by
        rw [hs]; intro h
        have : (5 : ℤ) ^ v * n' = 0 := by linarith
        have : (5 : ℤ) ^ v * n' ≠ 0 := by positivity
        contradiction
      rw [if_neg hne, hs, hu]
      push_cast
      rw [e1, e2]
      field_simp
  have hsum : ∑ h ∈ range M, ex ((m * (2 ^ (n₀ + P * h - 2 * J) : ℕ) : ℤ) / 5 ^ (2 * J)) =
      if m = 5 ^ v * n' then ∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)
      else starRingEnd ℂ (∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)) := by
    split_ifs with hs
    · apply Finset.sum_congr rfl
      intro h _
      rw [hterm, if_pos hs, one_mul]
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [hterm, if_neg hs, neg_one_mul, ex_neg]
  rw [norm_mul, hsum]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : ‖(1 / M : ℂ)‖ = 1 / M := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hn]
  split_ifs
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hMr]; linarith
  · rw [Complex.norm_conj, div_mul_eq_mul_div, one_mul, div_le_iff₀ hMr]; linarith

/-- A count of residues in one interval along the progression. -/
lemma count_ico_le {J P M n₀ j r₀ ℓ : ℕ} {β : ℝ} (hJ1 : 1 ≤ J) (hJj : J ≤ j)
    (hj : j ≤ 2 * J) (hℓ : r₀ + ℓ ≤ 5 ^ j)
    (hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    (((range M).filter (fun h => 2 ^ (n₀ - j + P * h) % 5 ^ j ∈ Ico r₀ (r₀ + ℓ))).card : ℝ) ≤
      M * ℓ / 5 ^ j + (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M := by
  have hB := block_B_bound (n₀ := n₀) (P := P) (M := M) (J := J) (j := j) (β := β) hj hJj hexp
  have hic := interval_count_le (j := j) (M := M) (r₀ := r₀) (ℓ := ℓ) (by omega) hℓ
    (fun h => 2 ^ (n₀ - j + P * h)) (fun v => if J ≤ 2 * (j - v) then β * M else M) hB.1
  have := (abs_le.1 hic).2
  linarith [hB.2]

/-- **The unsafe terms along the progression.** -/
lemma card_unsafe_sample {J P M n₀ p D a b : ℕ} {β : ℝ} (hJ1 : 1 ≤ J) (hJp : J ≤ p)
    (hp : p < 2 * J) (hn₀ : 2 * J ≤ n₀) (hab : a ≤ b) (hb : b ≤ 5 ^ (p + 1)) (hD : D ≤ 5 ^ (p + 1))
    (hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    (((range M).filter (fun h => ¬ Safe (5 ^ (p + 1)) D a b
        (xI J p (2 ^ (n₀ + P * h - 2 * J))))).card : ℝ) ≤
      M * (6 * D / 5 ^ (p + 1)) + 4 * ((1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M) := by
  classical
  set Q := 5 ^ (p + 1) with hQ
  set Disc := (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M with hDisc
  have hx : ∀ h, xI J p (2 ^ (n₀ + P * h - 2 * J)) = 2 ^ (n₀ - (p + 1) + P * h) % Q := by
    intro h
    unfold xI
    rw [← pow_add]
    congr 2
    omega
  set f : ℕ → ℕ := fun h => 2 ^ (n₀ - (p + 1) + P * h) % Q with hf
  -- the four intervals
  have e1 : Ico 0 (min D Q) = Ico 0 (0 + min D Q) := by rw [zero_add]
  have e2 : Ico (Q - D) Q = Ico (Q - D) ((Q - D) + D) := by rw [Nat.sub_add_cancel hD]
  have e3 : Ico (a - D) (min (a + D) Q) = Ico (a - D) ((a - D) + (min (a + D) Q - (a - D))) := by
    rw [Nat.add_sub_cancel' (by omega)]
  have e4 : Ico (b - D) (min (b + D) Q) = Ico (b - D) ((b - D) + (min (b + D) Q - (b - D))) := by
    rw [Nat.add_sub_cancel' (by omega)]
  have hsub : (range M).filter (fun h => ¬ Safe Q D a b (xI J p (2 ^ (n₀ + P * h - 2 * J)))) ⊆
      ((range M).filter (fun h => f h ∈ Ico 0 (0 + min D Q))) ∪
      ((range M).filter (fun h => f h ∈ Ico (Q - D) ((Q - D) + D))) ∪
      ((range M).filter (fun h => f h ∈ Ico (a - D) ((a - D) + (min (a + D) Q - (a - D))))) ∪
      ((range M).filter (fun h => f h ∈ Ico (b - D) ((b - D) + (min (b + D) Q - (b - D))))) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    rw [hx] at hh
    have hfQ : f h < Q := Nat.mod_lt _ (by positivity)
    have := not_safe_mem hfQ hab hb hh.2
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hcr : (((range M).filter (fun h => ¬ Safe Q D a b
      (xI J p (2 ^ (n₀ + P * h - 2 * J))))).card : ℝ) ≤
      ((range M).filter (fun h => f h ∈ Ico 0 (0 + min D Q))).card +
      ((range M).filter (fun h => f h ∈ Ico (Q - D) ((Q - D) + D))).card +
      ((range M).filter (fun h => f h ∈ Ico (a - D) ((a - D) + (min (a + D) Q - (a - D))))).card +
      ((range M).filter (fun h => f h ∈ Ico (b - D) ((b - D) + (min (b + D) Q - (b - D))))).card := by
    exact_mod_cast hc
  have k1 := count_ico_le (n₀ := n₀) (P := P) (M := M) (j := p + 1) (r₀ := 0)
    (ℓ := min D Q) hJ1 (by omega) (by omega) (by rw [zero_add]; exact min_le_right _ _) hexp
  have k2 := count_ico_le (n₀ := n₀) (P := P) (M := M) (j := p + 1) (r₀ := Q - D)
    (ℓ := D) hJ1 (by omega) (by omega) (by omega) hexp
  have k3 := count_ico_le (n₀ := n₀) (P := P) (M := M) (j := p + 1) (r₀ := a - D)
    (ℓ := min (a + D) Q - (a - D)) hJ1 (by omega) (by omega)
    (by rw [Nat.add_sub_cancel' (by omega)]; exact min_le_right _ _) hexp
  have k4 := count_ico_le (n₀ := n₀) (P := P) (M := M) (j := p + 1) (r₀ := b - D)
    (ℓ := min (b + D) Q - (b - D)) hJ1 (by omega) (by omega)
    (by rw [Nat.add_sub_cancel' (by omega)]; exact min_le_right _ _) hexp
  have hl1 : ((min D Q : ℕ) : ℝ) ≤ D := by exact_mod_cast min_le_left _ _
  have hl3 : ((min (a + D) Q - (a - D) : ℕ) : ℝ) ≤ 2 * D := by
    have : min (a + D) Q - (a - D) ≤ 2 * D := by omega
    exact_mod_cast this
  have hl4 : ((min (b + D) Q - (b - D) : ℕ) : ℝ) ≤ 2 * D := by
    have : min (b + D) Q - (b - D) ≤ 2 * D := by omega
    exact_mod_cast this
  have hQr : (0 : ℝ) < (5 : ℝ) ^ (p + 1) := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hQc : ((Q : ℕ) : ℝ) = (5 : ℝ) ^ (p + 1) := by rw [hQ]; push_cast; ring
  have hsum : (M : ℝ) * (min D Q : ℕ) / 5 ^ (p + 1) + M * D / 5 ^ (p + 1) +
      M * ((min (a + D) Q - (a - D) : ℕ) : ℝ) / 5 ^ (p + 1) +
      M * ((min (b + D) Q - (b - D) : ℕ) : ℝ) / 5 ^ (p + 1) ≤ M * (6 * D / 5 ^ (p + 1)) := by
    have e1 : (M : ℝ) * (min D Q : ℕ) / 5 ^ (p + 1) + M * D / 5 ^ (p + 1) +
        M * ((min (a + D) Q - (a - D) : ℕ) : ℝ) / 5 ^ (p + 1) +
        M * ((min (b + D) Q - (b - D) : ℕ) : ℝ) / 5 ^ (p + 1) =
        M * (((min D Q : ℕ) : ℝ) + D + ((min (a + D) Q - (a - D) : ℕ) : ℝ) +
          ((min (b + D) Q - (b - D) : ℕ) : ℝ)) / 5 ^ (p + 1) := by ring
    have e2 : (M : ℝ) * (6 * D / 5 ^ (p + 1)) = M * (6 * D) / 5 ^ (p + 1) := by ring
    rw [e1, e2]
    gcongr
    linarith
  simp only [hf] at k1 k2 k3 k4 hcr
  linarith

end ZeroFreePowers
