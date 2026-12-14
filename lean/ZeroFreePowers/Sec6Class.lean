import ZeroFreePowers.Sec6Window

/-!
# Section 6: one class of exponents (the explicit form of Theorem 6.1)

`class_bad_explicit`: for the class `C = {n ∈ [N₀, N₀ + X) : n ≡ a (mod P)}`, if every
progression of the right length satisfies the exponential sum bound `≤ β M'` for
`J/2 ≤ γ ≤ 2J`, then
`#{n ∈ C : ¬ GoodWindow} ≤ 2 + q 10^d (2d 10^m e)(M (10^-m + 5^-J) + (1+4J)(2β + 5^-⌊J/2⌋) M)`
with `q = ⌊J/m⌋`, `e` the Chernoff factor and `M ≤ |C|` the number of class elements `≥ 8J`.
-/

namespace ZeroFreePowers

open Finset

lemma lt_ceil_div_iff {h Y P : ℕ} (hP : 1 ≤ P) : h < (Y + P - 1) / P ↔ h * P < Y := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul]
  omega

/-- **The class from `B₀` on is a progression.** -/
lemma class_param {N₀ X P a B₀ : ℕ} (hP : 1 ≤ P) :
    ∃ n₀ M : ℕ, B₀ ≤ n₀ ∧ (M : ℝ) ≤ X / P + 1 ∧ (X : ℝ) / P - B₀ / P - 1 ≤ M ∧
      (∀ h < M, n₀ + P * h ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)) ∧
      (∀ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P), B₀ ≤ n →
        ∃ h < M, n = n₀ + P * h) := by
  set B₁ := max N₀ B₀ with hB₁
  set e := (a % P + P - B₁ % P) % P with he
  set n₀ := B₁ + e with hn₀
  have heP : e < P := Nat.mod_lt _ (by omega)
  have hn₀mod : n₀ % P = a % P := by
    have hB := Nat.div_add_mod B₁ P
    have hr := Nat.mod_lt B₁ (show 0 < P by omega)
    have hs := Nat.mod_lt a (show 0 < P by omega)
    rw [hn₀, he]
    rcases le_or_gt (B₁ % P) (a % P) with h | h
    · have e1 : (a % P + P - B₁ % P) % P = a % P - B₁ % P := by
        rw [show a % P + P - B₁ % P = (a % P - B₁ % P) + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [e1, show B₁ + (a % P - B₁ % P) = a % P + P * (B₁ / P) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_mod]
    · have e1 : (a % P + P - B₁ % P) % P = a % P + P - B₁ % P := Nat.mod_eq_of_lt (by omega)
      rw [e1, show B₁ + (a % P + P - B₁ % P) = a % P + P * (B₁ / P + 1) by
        rw [Nat.mul_add, mul_one]; omega, Nat.add_mul_mod_self_left, Nat.mod_mod]
  set M := (N₀ + X - n₀ + P - 1) / P with hM
  have hmem : ∀ h, h < M ↔ n₀ + P * h < N₀ + X := by
    intro h
    rw [hM, lt_ceil_div_iff hP]
    have : h * P = P * h := mul_comm _ _
    omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  refine ⟨n₀, M, by omega, ?_, ?_, ?_, ?_⟩
  · have h1 : M * P ≤ N₀ + X - n₀ + P - 1 := Nat.div_mul_le_self _ _
    have h2 : (M : ℝ) * P ≤ X + P := by
      have : M * P ≤ X + P := by omega
      exact_mod_cast this
    rw [show (X : ℝ) / P + 1 = (X + P) / P by field_simp, le_div_iff₀ hPr]
    exact h2
  · have h1 : N₀ + X - n₀ ≤ P * M := by
      have := Nat.lt_mul_div_succ (N₀ + X - n₀ + P - 1) (show 0 < P by omega)
      rw [← hM, Nat.mul_add, mul_one] at this
      omega
    have h2 : (X : ℝ) ≤ M * P + B₀ + P := by
      have : X ≤ P * M + B₀ + P := by omega
      have : (X : ℝ) ≤ P * M + B₀ + P := by exact_mod_cast this
      linarith
    have e : (X : ℝ) / P - B₀ / P - 1 = (X - B₀ - P) / P := by field_simp
    rw [e, div_le_iff₀ hPr]
    linarith
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, (hmem h).1 hh⟩, ?_⟩
    rw [Nat.add_mul_mod_self_left, hn₀mod]
  · intro n hn hBn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hn₀n : n₀ ≤ n := by
      by_contra hlt
      push Not at hlt
      obtain ⟨f, hf⟩ : ∃ f, n = B₁ + f := ⟨n - B₁, by omega⟩
      have hfe : f < e := by omega
      have hmod : (B₁ + f) % P = (B₁ + e) % P := by rw [← hf, hn.2, ← hn₀mod]
      have hmod' : f % P = e % P := Nat.ModEq.add_left_cancel' B₁ hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt heP] at hmod'
      omega
    have hdvd : P ∣ n - n₀ := by
      apply (Nat.modEq_iff_dvd' hn₀n).1
      rw [Nat.ModEq, hn₀mod, hn.2]
    obtain ⟨h, hh⟩ := hdvd
    refine ⟨h, (hmem h).2 (by omega), by omega⟩

/-- The class below `B₀`. -/
lemma card_class_below_le {N₀ X P a B₀ : ℕ} (hP : 1 ≤ P) :
    (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < B₀)).card : ℝ) ≤ B₀ / P + 1 := by
  have hc : ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < B₀)).card ≤ B₀ / P + 1 := by
    calc ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < B₀)).card
        ≤ (range (B₀ / P + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun n => n / P)
          · intro n hn
            simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn
            simp only [Finset.coe_range, Set.mem_Iio]
            have := Nat.div_le_div_right (c := P) hn.2.2.le
            omega
          · intro n hn n' hn' h
            simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn hn'
            simp only at h
            rw [← Nat.div_add_mod n P, ← Nat.div_add_mod n' P, h, hn.2.1, hn'.2.1]
      _ = B₀ / P + 1 := Finset.card_range _
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h1 : ((B₀ / P : ℕ) : ℝ) ≤ (B₀ : ℝ) / P := Nat.cast_div_le
  have h2 : (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < B₀)).card : ℝ) ≤
      ((B₀ / P + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at h2
  linarith

/-- A good window from good blocks. -/
lemma goodWindow_of_blocks {d J m x : ℕ} {θ δ : ℝ} (hd : 1 ≤ d) (hdm : d ≤ m) (h2dJ : 2 * d ≤ J)
    (hθ : 0 ≤ θ) (hm2J : m ≤ J) (hwin : θ + 2 * m / J + 2 * (d - 1 : ℝ) / m ≤ δ)
    (hx : 10 ^ (2 * J) ≤ x)
    (hgood : ∀ i < J / m, ∀ w < 10 ^ d, x / 10 ^ (J + i * m) % 10 ^ m ∉ badWords d w m θ) :
    GoodWindow d δ J x := by
  refine ⟨hx, fun w hw => ?_⟩
  have hblk : ∀ i < J / m, ∀ w < 10 ^ d,
      |(blockCount d w (x / 10 ^ (J + i * m) % 10 ^ m) (m - d + 1) : ℝ) -
        (m - d + 1 : ℕ) / 10 ^ d| ≤ θ * (m - d + 1 : ℕ) := by
    intro i hi w hw
    have := hgood i hi w hw
    unfold badWords at this
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_lt] at this
    exact this (Nat.mod_lt _ (by positivity))
  refine (window_of_blocks hd hdm (by omega) hθ hblk w hw).trans ?_
  set q := J / m with hq
  have hm0 : 0 < m := by omega
  have hqm : q * m ≤ J := Nat.div_mul_le_self J m
  have hJq : J < (q + 1) * m := by
    have := Nat.lt_div_mul_add (a := J) hm0
    rw [hq]; nlinarith
  have hident : q * (m - d + 1) + q * (d - 1) = q * m := by
    rw [← Nat.mul_add]; congr 1; omega
  have hrest : J - d + 1 - q * (m - d + 1) ≤ m + q * (d - 1) := by
    have : (q + 1) * m = q * m + m := by ring
    omega
  have hT : (J : ℝ) / 2 ≤ ((J - d + 1 : ℕ) : ℝ) := by
    have : J ≤ 2 * (J - d + 1) := by omega
    have : (J : ℝ) ≤ 2 * ((J - d + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hT0 : (0 : ℝ) < ((J - d + 1 : ℕ) : ℝ) := by linarith
  have hqr : (q : ℝ) * m ≤ J := by exact_mod_cast hqm
  have hrest' : ((J - d + 1 - q * (m - d + 1) : ℕ) : ℝ) ≤ m + q * (d - 1 : ℝ) := by
    have : ((J - d + 1 - q * (m - d + 1) : ℕ) : ℝ) ≤ ((m + q * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hrest
    push_cast [Nat.cast_sub hd] at this
    exact this
  have hd1 : (0 : ℝ) ≤ (d - 1 : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq' : (q : ℝ) ≤ J / m := by rw [le_div_iff₀ hmr]; exact hqr
  have key : ((J - d + 1 - q * (m - d + 1) : ℕ) : ℝ) / ((J - d + 1 : ℕ) : ℝ) ≤
      2 * m / J + 2 * (d - 1 : ℝ) / m := by
    rw [div_le_iff₀ hT0]
    calc ((J - d + 1 - q * (m - d + 1) : ℕ) : ℝ) ≤ m + q * (d - 1 : ℝ) := hrest'
      _ ≤ m + J / m * (d - 1 : ℝ) := by nlinarith
      _ = (2 * m / J + 2 * (d - 1 : ℝ) / m) * (J / 2) := by field_simp
      _ ≤ (2 * m / J + 2 * (d - 1 : ℝ) / m) * ((J - d + 1 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

/-- The exponential sums along the progression at one block give the discrepancy bound. -/
lemma block_B_bound {n₀ P M J j : ℕ} {β : ℝ} (hj : j ≤ 2 * J) (hJj : J ≤ j)
    (hexp : ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
      ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    (∀ v < j, ∀ t', ¬ 5 ∣ t' →
      ‖∑ h ∈ range M, ex ((5 ^ v * t' * 2 ^ (n₀ - j + P * h) : ℕ) / 5 ^ j)‖ ≤
        (if J ≤ 2 * (j - v) then β * M else M)) ∧
    (1 + 2 * (j : ℝ)) * ∑ v ∈ range j, (if J ≤ 2 * (j - v) then β * M else (M : ℝ)) / 5 ^ v ≤
      (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  constructor
  · intro v hv t' ht'
    have hscale : ∀ h, ex ((5 ^ v * t' * 2 ^ (n₀ - j + P * h) : ℕ) / 5 ^ j) =
        ex (((t' * 2 ^ (n₀ - j)) * (2 ^ P) ^ h : ℕ) / 5 ^ (j - v)) := by
      intro h
      congr 1
      have e1 : (5 : ℝ) ^ j = 5 ^ v * 5 ^ (j - v) := by rw [← pow_add]; congr 1; omega
      have e2 : (2 : ℝ) ^ (n₀ - j + P * h) = 2 ^ (n₀ - j) * (2 ^ P) ^ h := by
        rw [pow_add, pow_mul]
      push_cast
      rw [e1, e2]
      field_simp
    simp_rw [hscale]
    split_ifs with hJv
    · apply hexp (j - v) (t' * 2 ^ (n₀ - j)) hJv (by omega)
      intro h5
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 h5 with h | h
      · exact ht' h
      · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h; omega
    · refine (norm_sum_le _ _).trans ?_
      simp [norm_ex]
  · have hgeo : ∑ v ∈ range j, (1 / 5 : ℝ) ^ v ≤ 5 / 4 := by
      have := geom_sum_Ico_le_of_lt_one (x := (1 / 5 : ℝ)) (m := 0) (n := j) (by norm_num)
        (by norm_num)
      rw [Finset.range_eq_Ico]
      norm_num at this ⊢
      linarith
    have htail : ∑ v ∈ (range j).filter (fun v => ¬ J ≤ 2 * (j - v)), (1 / 5 : ℝ) ^ v ≤
        (1 / 5 : ℝ) ^ (J / 2) := by
      have hsub : (range j).filter (fun v => ¬ J ≤ 2 * (j - v)) ⊆ Ico (J / 2 + 1) j := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_range, not_le] at hv
        rw [Finset.mem_Ico]
        omega
      calc ∑ v ∈ (range j).filter (fun v => ¬ J ≤ 2 * (j - v)), (1 / 5 : ℝ) ^ v
          ≤ ∑ v ∈ Ico (J / 2 + 1) j, (1 / 5 : ℝ) ^ v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 / 5 : ℝ) ^ (J / 2 + 1) / (1 - 1 / 5) :=
            geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
        _ ≤ (1 / 5 : ℝ) ^ (J / 2) := by
            have e : (1 / 5 : ℝ) ^ (J / 2 + 1) / (1 - 1 / 5) = (1 / 5 : ℝ) ^ (J / 2) / 4 := by
              rw [pow_succ]; ring
            rw [e]
            have : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (J / 2) := by positivity
            linarith
    have hsplit : ∑ v ∈ range j, (if J ≤ 2 * (j - v) then β * M else (M : ℝ)) / 5 ^ v ≤
        |β| * M * (5 / 4) + M * (1 / 5 : ℝ) ^ (J / 2) := by
      have e : ∀ v, (if J ≤ 2 * (j - v) then β * M else (M : ℝ)) / 5 ^ v ≤
          |β| * M * (1 / 5 : ℝ) ^ v + (if J ≤ 2 * (j - v) then 0 else (M : ℝ) * (1 / 5 : ℝ) ^ v) := by
        intro v
        have h5 : (1 / 5 : ℝ) ^ v = 1 / 5 ^ v := by rw [div_pow, one_pow]
        have h2 : (0 : ℝ) ≤ 1 / 5 ^ v := by positivity
        split_ifs
        · rw [h5]
          have h1 : β * M ≤ |β| * M := mul_le_mul_of_nonneg_right (le_abs_self β) hM0
          calc β * M / 5 ^ v = β * M * (1 / 5 ^ v) := by ring
            _ ≤ |β| * M * (1 / 5 ^ v) := mul_le_mul_of_nonneg_right h1 h2
            _ = |β| * M * (1 / 5 ^ v) + 0 := by ring
        · rw [h5]
          have h3 : 0 ≤ |β| * M * (1 / 5 ^ v) := by positivity
          calc (M : ℝ) / 5 ^ v = M * (1 / 5 ^ v) := by ring
            _ ≤ |β| * M * (1 / 5 ^ v) + M * (1 / 5 ^ v) := by linarith
      calc ∑ v ∈ range j, (if J ≤ 2 * (j - v) then β * M else (M : ℝ)) / 5 ^ v
          ≤ ∑ v ∈ range j, (|β| * M * (1 / 5 : ℝ) ^ v +
              (if J ≤ 2 * (j - v) then 0 else (M : ℝ) * (1 / 5 : ℝ) ^ v)) :=
            Finset.sum_le_sum fun v _ => e v
        _ = |β| * M * ∑ v ∈ range j, (1 / 5 : ℝ) ^ v +
              M * ∑ v ∈ (range j).filter (fun v => ¬ J ≤ 2 * (j - v)), (1 / 5 : ℝ) ^ v := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
              zero_add, ← Finset.mul_sum]
        _ ≤ |β| * M * (5 / 4) + M * (1 / 5 : ℝ) ^ (J / 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hgeo (by positivity)
            · exact mul_le_mul_of_nonneg_left htail hM0
    have hj' : (1 + 2 * (j : ℝ)) ≤ 1 + 4 * J := by
      have : (j : ℝ) ≤ 2 * J := by exact_mod_cast hj
      linarith
    calc (1 + 2 * (j : ℝ)) * ∑ v ∈ range j, (if J ≤ 2 * (j - v) then β * M else (M : ℝ)) / 5 ^ v
        ≤ (1 + 4 * J) * (|β| * M * (5 / 4) + M * (1 / 5 : ℝ) ^ (J / 2)) := by
          apply mul_le_mul hj' hsplit (Finset.sum_nonneg fun v _ => by
            split_ifs
            · exact div_nonneg (by
                have := hexp J 1 (by omega) (by omega) (by norm_num)
                exact le_trans (norm_nonneg _) this) (by positivity)
            · positivity) (by positivity)
      _ ≤ (1 + 4 * J) * ((2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h0 : 0 ≤ |β| * M := by positivity
          have e : (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M =
              2 * (|β| * M) + M * (1 / 5 : ℝ) ^ (J / 2) := by ring
          rw [e]
          linarith
      _ = (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M := by ring

/-- **The explicit bound for one class.** -/
theorem class_bad_explicit {P N₀ X a J m d : ℕ} {θ δ β : ℝ} (hP : 1 ≤ P) (hd : 1 ≤ d)
    (hdm : d ≤ m) (h2dJ : 2 * d ≤ J) (hm2 : 2 * m ≤ J) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hwin : θ + 2 * m / J + 2 * (d - 1 : ℝ) / m ≤ δ)
    (hexp : ∀ M : ℕ, (X : ℝ) / P - (8 * J : ℕ) / P - 1 ≤ M → (M : ℝ) ≤ X / P + 1 →
      ∀ γ u : ℕ, J ≤ 2 * γ → γ ≤ 2 * J → ¬ 5 ∣ u →
        ‖∑ h ∈ range M, ex ((u * (2 ^ P) ^ h : ℕ) / 5 ^ γ)‖ ≤ β * M) :
    ∃ M : ℕ, (M : ℝ) ≤ ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card ∧
      (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ¬ GoodWindow d δ J (2 ^ n))).card : ℝ) ≤
        (8 * J : ℕ) / P + 1 + (J / m : ℕ) * 10 ^ d *
          (2 * d * 10 ^ m * Real.exp (-(θ ^ 2 * ((m - d + 1) / d : ℕ) / 4))) *
          (M * (1 / 10 ^ m + 1 / 5 ^ J) + (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M) := by
  classical
  obtain ⟨n₀, M, hn₀, hMu, hMl, hmemC, hcov⟩ := class_param (N₀ := N₀) (X := X) (a := a)
    (B₀ := 8 * J) hP
  set C := (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) with hC
  have hexpM := hexp M (by push_cast at hMl ⊢; linarith) hMu
  refine ⟨M, ?_, ?_⟩
  · -- the progression lies in the class
    have hsub : (range M).image (fun h => n₀ + P * h) ⊆ C := by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hn
      exact hmemC h (Finset.mem_range.1 hh)
    have hinj : Set.InjOn (fun h => n₀ + P * h) ↑(range M) := by
      intro h _ h' _ hhh
      simp only at hhh
      have : P * h = P * h' := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    exact_mod_cast this
  · set q := J / m with hq
    have hm1 : 1 ≤ m := by omega
    have hqm : q * m ≤ J := Nat.div_mul_le_self J m
    -- the bad elements
    have hsub : (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ¬ GoodWindow d δ J (2 ^ n)) ⊆
        (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < 8 * J) ∪
          ((range M).filter (fun h => ∃ i < q, ∃ w < 10 ^ d,
            2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).image
              (fun h => n₀ + P * h) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      by_cases hsmall : n < 8 * J
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn.1, hn.2.1, hsmall⟩)
      · obtain ⟨h, hh, rfl⟩ := hcov n (Finset.mem_filter.2 ⟨hn.1, hn.2.1⟩) (by omega)
        apply Finset.mem_union_right
        apply Finset.mem_image.2
        refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_range.2 hh, ?_⟩, rfl⟩
        by_contra hnone
        push Not at hnone
        apply hn.2.2
        apply goodWindow_of_blocks hd hdm h2dJ hθ0 (by omega) hwin
        · calc 10 ^ (2 * J) = 100 ^ J := by rw [pow_mul]; norm_num
            _ ≤ 256 ^ J := Nat.pow_le_pow_left (by norm_num) J
            _ = 2 ^ (8 * J) := by rw [pow_mul]; norm_num
            _ ≤ 2 ^ (n₀ + P * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · intro i hi w hw
          exact hnone i hi w hw
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcr : (((Ico N₀ (N₀ + X)).filter
        (fun n => n % P = a % P ∧ ¬ GoodWindow d δ J (2 ^ n))).card : ℝ) ≤
        ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < 8 * J)).card +
          ((range M).filter (fun h => ∃ i < q, ∃ w < 10 ^ d,
            2 ^ (n₀ + P * h) / 10 ^ (J + i * m) % 10 ^ m ∈ badWords d w m θ)).card := by
      have := hc.trans (Nat.add_le_add_left Finset.card_image_le _)
      exact_mod_cast this
    have hsmall := card_class_below_le (N₀ := N₀) (X := X) (a := a) (B₀ := 8 * J) hP
    -- the progression
    have hB : ∀ i < q, ∀ v < J + (i + 1) * m, ∀ t', ¬ 5 ∣ t' →
        ‖∑ h ∈ range M, ex ((5 ^ v * t' * 2 ^ (n₀ - (J + (i + 1) * m) + P * h) : ℕ) /
          5 ^ (J + (i + 1) * m))‖ ≤
        (if J ≤ 2 * (J + (i + 1) * m - v) then β * M else M) := by
      intro i hi
      have : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
      exact (block_B_bound (n₀ := n₀) (j := J + (i + 1) * m) (by omega) (by omega)
        (fun γ u h1 h2 h3 => hexpM γ u h1 h2 h3)).1
    have hD : ∀ i < q, (1 + 2 * ((J + (i + 1) * m : ℕ) : ℝ)) *
        ∑ v ∈ range (J + (i + 1) * m),
          (if J ≤ 2 * (J + (i + 1) * m - v) then β * M else (M : ℝ)) / 5 ^ v ≤
        (1 + 4 * J) * (2 * |β| + (1 / 5 : ℝ) ^ (J / 2)) * M := by
      intro i hi
      have : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
      exact (block_B_bound (n₀ := n₀) (j := J + (i + 1) * m) (by omega) (by omega)
        (fun γ u h1 h2 h3 => hexpM γ u h1 h2 h3)).2
    have hprog := prog_bad_le (n₀ := n₀) (P := P) (M := M) (J := J) (m := m) (d := d) (q := q)
      (θ := θ) hd hdm hqm hm1 (by omega) hθ0 hθ1 _
      (fun i v => if J ≤ 2 * (J + (i + 1) * m - v) then β * M else (M : ℝ)) hB hD
    linarith

end ZeroFreePowers
