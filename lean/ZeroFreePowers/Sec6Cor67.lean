import ZeroFreePowers.Sec6RunCount

/-!
# Corollary 6.7: the longest run of zeros in the remote window

With `J = ⌊L^(3/2-ε)⌋` and `J/10^t` in a fixed compact subinterval of `(0, ∞)`, the proportion of
a class whose remote window contains no `t` consecutive zeros (the longest zero run `R` satisfies
`R < t`) is `exp(-(9/10) J/10^t) + o(1)`, uniformly over intervals, classes and `t`.
-/

namespace ZeroFreePowers

open Finset Filter
open scoped Topology

lemma alt_exp_bound {Λ : ℝ} (hΛ : 0 ≤ Λ) {K : ℕ} (hK : Λ / (K + 1) ≤ 1 / 2) :
    |∑ k ∈ range K, (-1 : ℝ) ^ k * (Λ ^ k / k.factorial) - Real.exp (-Λ)| ≤
      2 * (Λ ^ K / K.factorial) := by
  have h := Complex.exp_bound' (x := ((-Λ : ℝ) : ℂ)) (n := K) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hΛ]
    push_cast
    exact hK)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hΛ] at h
  have e : Complex.exp ((-Λ : ℝ) : ℂ) - ∑ m ∈ range K, ((-Λ : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp (-Λ) - ∑ m ∈ range K, (-Λ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  rw [abs_sub_comm]
  have e2 : ∑ k ∈ range K, (-1 : ℝ) ^ k * (Λ ^ k / k.factorial) =
      ∑ m ∈ range K, (-Λ) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [neg_pow]
    ring
  rw [e2]
  linarith

lemma log_ten_ge : (3 / 2 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [h1]
  have h2 := exp_half_le_two
  have h3 := Real.exp_one_lt_d9
  have h4 : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  nlinarith

lemma t_le_log {J t : ℕ} {L lam : ℝ} (hlam : 0 < lam) (hJ1 : 1 ≤ J) (hL : 1 ≤ L)
    (hJL : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2)) (hμ : lam ≤ J / 10 ^ t) :
    (t : ℝ) ≤ Real.log L + |Real.log lam| := by
  have h10 : (0 : ℝ) < 10 ^ t := by positivity
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  have h1 : lam * 10 ^ t ≤ J := by rwa [le_div_iff₀ h10] at hμ
  have h2 : Real.log lam + t * Real.log 10 ≤ (3 / 2) * Real.log L := by
    have := Real.log_le_log (by positivity) (h1.trans hJL)
    rw [Real.log_mul hlam.ne' h10.ne', Real.log_pow, Real.log_rpow (by linarith)] at this
    exact this
  have hlog10 := log_ten_ge
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have habs : -Real.log lam ≤ |Real.log lam| := neg_le_abs _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 := mul_le_mul_of_nonneg_left hlog10 ht0
  linarith [abs_nonneg (Real.log lam)]

lemma t_sq_le {J t : ℕ} {lam : ℝ} (hlam : 0 < lam) (hμ : lam ≤ J / 10 ^ t) :
    (t : ℝ) ^ 2 ≤ J / lam := by
  have h10 : (0 : ℝ) < 10 ^ t := by positivity
  have h1 : (10 : ℝ) ^ t ≤ J / lam := by
    rw [le_div_iff₀ hlam]
    rw [le_div_iff₀ h10] at hμ
    linarith
  have h2 : t ^ 2 ≤ 10 ^ t := by
    have := Nat.lt_two_pow_self (n := t)
    calc t ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 4 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 10 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc (t : ℝ) ^ 2 ≤ (10 : ℝ) ^ t := by exact_mod_cast h2
    _ ≤ J / lam := h1

noncomputable instance (J t : ℕ) (d : ℕ → ℕ) : Decidable (HasZeroRun J t d) := Classical.dec _

set_option maxHeartbeats 8000000 in
/-- **Corollary 6.7**, from Lemma 6.4. -/
theorem cor_6_7 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) {lam₁ lam₂ δ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a t : ℕ,
      lam₁ ≤ (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) / 10 ^ t →
      (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) / 10 ^ t ≤ lam₂ →
      |(((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
          ¬ HasZeroRun ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ t
            (winDigits ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ n))).card : ℝ) -
        Real.exp (-(9 / 10 * ((⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) / 10 ^ t))) *
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card| ≤
        δ * ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam
  -- the order of the Bonferroni bounds
  have hfact := FloorSemiring.tendsto_pow_div_factorial_atTop lam₂
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfact.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 6 by positivity)))
  set M := N + ⌈lam₂⌉₊ with hM
  set K₁ := 2 * M + 2 with hK₁
  have hrem : ∀ K, 2 * M + 1 ≤ K → 2 * (lam₂ ^ K / K.factorial) ≤ δ / 3 := by
    intro K hK
    have := hN K (by omega)
    linarith
  have hKlam : ∀ K, 2 * M + 1 ≤ K → lam₂ / (K + 1) ≤ 1 / 2 := by
    intro K hK
    have h1 : lam₂ ≤ ⌈lam₂⌉₊ := Nat.le_ceil _
    have h2 : (2 * (⌈lam₂⌉₊ : ℝ)) + 1 ≤ K := by
      have : 2 * ⌈lam₂⌉₊ + 1 ≤ K := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Theorem 6.5
  obtain ⟨c₃, c₄, C₆₅, hc₃, hc₄, X₁, h65⟩ := thm_6_5 hκ0 hκ1 h64 hε0 hε1
  set C' := max C₆₅ 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- thresholds
  set K₂ := |Real.log lam₁| + 1 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set Lt := max 3 ((4 * K₁ * (1 + K₂) / (ε ^ 2 * c₃)) ^ (1 / ε)) with hLt
  obtain ⟨X₂, hX₂⟩ := small_eventually (C := 2 ^ K₁ * C') hε0 hε1 hc₄
    (show 0 < δ / (6 * K₁) by positivity) K₁
  set lam' := max lam₂ 1 with hlam'
  set T₁ := lam' ^ K₁ * (K₁ + 1) * (1 / Real.sqrt lam₁ + K₁ + 1) * (6 * K₁ / δ) with hT₁
  obtain ⟨X₃, hX₃⟩ := J_large hε1 (⌈T₁ ^ 2⌉₊ + ⌈4 / lam₁⌉₊ + 2 * K₁ + ⌈lam₂⌉₊ + 1)
  refine ⟨max (max X₁ X₂) (max X₃ ⌈(5 : ℝ) ^ Lt⌉₊), fun X hX N₀ a t hμ1 hμ2 => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX5 : (5 : ℝ) ^ Lt ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  set L := L5 X with hLdef
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hLt'
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ L by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  set J := ⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ with hJdef
  have hJbig : ⌈T₁ ^ 2⌉₊ + ⌈4 / lam₁⌉₊ + 2 * K₁ + ⌈lam₂⌉₊ + 1 ≤ J := hX₃ X hX3
  have hJ1 : 1 ≤ J := by omega
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJL : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  set μ := (J : ℝ) / 10 ^ t with hμ
  set Λ := 9 / 10 * μ with hΛ
  have hμ0 : 0 < μ := lt_of_lt_of_le hlam₁ hμ1
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ2 : Λ ≤ lam₂ := by rw [hΛ]; linarith
  -- facts on `t`
  have ht1 : 1 ≤ t := by
    by_contra h
    have ht0 : t = 0 := by omega
    rw [hμ, ht0, pow_zero, div_one] at hμ2
    have : (⌈lam₂⌉₊ : ℝ) + 1 ≤ J := by exact_mod_cast (show ⌈lam₂⌉₊ + 1 ≤ J by omega)
    linarith [Nat.le_ceil lam₂]
  have htsq := t_sq_le hlam₁ hμ1
  have htlog := t_le_log hlam₁ hJ1 hL1 hJL hμ1
  have hsqrtJ : (t : ℝ) ≤ Real.sqrt (J / lam₁) := by
    rw [show (t : ℝ) = Real.sqrt ((t : ℝ) ^ 2) by rw [Real.sqrt_sq (Nat.cast_nonneg t)]]
    exact Real.sqrt_le_sqrt htsq
  have htJ : t + K₁ ≤ J := by
    have h4 : (4 / lam₁ : ℝ) ≤ J := by
      have : (⌈4 / lam₁⌉₊ : ℝ) ≤ J := by exact_mod_cast (show ⌈4 / lam₁⌉₊ ≤ J by omega)
      linarith [Nat.le_ceil (4 / lam₁)]
    have h5 : (t : ℝ) ≤ J / 2 := by
      have h6 : J / lam₁ ≤ (J / 2) ^ 2 := by
        rw [div_le_iff₀ hlam₁]
        have : (J : ℝ) * 4 ≤ J * (J * lam₁) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hlam₁] at h4
          linarith
        nlinarith
      have h7 : Real.sqrt (J / lam₁) ≤ J / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact h6
      linarith
    have h8 : (2 * K₁ : ℝ) ≤ J := by exact_mod_cast (show 2 * K₁ ≤ J by omega)
    have : (t + K₁ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  -- the number of positions
  have hr65 : ∀ k < K₁, ∀ r : ℕ, r ≤ k * (t + 1) → ∀ p : Fin r → ℕ, Function.Injective p →
      (∀ i, J ≤ p i ∧ p i < 2 * J) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |((((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).filter
          (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) -
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card /
            10 ^ r| ≤
        C' * Real.exp (-(c₄ * L ^ (2 * ε))) *
          ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
    intro k hk r hr p hpinj hp
    have hrlog : (r : ℝ) * Real.log L ≤ c₃ * L ^ (2 * ε) := by
      have hr' : (r : ℝ) ≤ K₁ * (Real.log L + K₂) := by
        have : (r : ℝ) ≤ k * (t + 1) := by exact_mod_cast hr
        have hk' : (k : ℝ) ≤ K₁ := by exact_mod_cast hk.le
        have : (t : ℝ) + 1 ≤ Real.log L + K₂ := by rw [hK₂]; linarith
        nlinarith [show (0 : ℝ) ≤ k by positivity, show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity]
      have hlog2 : Real.log L ^ 2 ≤ (4 / ε ^ 2) * L ^ ε := by
        have h := Real.log_le_rpow_div (x := L) (by linarith) (show 0 < ε / 2 by positivity)
        have hsq : (L ^ (ε / 2)) ^ 2 = L ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        have h0 : 0 ≤ Real.log L := by linarith
        calc Real.log L ^ 2 ≤ (L ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ = (4 / ε ^ 2) * L ^ ε := by rw [div_pow, hsq]; field_simp; ring
      have hLε : 4 * K₁ * (1 + K₂) / (ε ^ 2 * c₃) ≤ L ^ ε :=
        le_rpow_of_rpow_inv_le hε0 (by positivity) (le_trans (le_max_right _ _) hLt')
      have hsplit : L ^ (2 * ε) = L ^ ε * L ^ ε := by
        rw [← Real.rpow_add (by linarith)]
        ring_nf
      have hLε0 : 0 ≤ L ^ ε := by positivity
      calc (r : ℝ) * Real.log L ≤ K₁ * (Real.log L + K₂) * Real.log L :=
            mul_le_mul_of_nonneg_right hr' (by linarith)
        _ ≤ K₁ * (1 + K₂) * Real.log L ^ 2 := by
          have hl : Real.log L ≤ Real.log L ^ 2 := by nlinarith
          have h1 := mul_le_mul_of_nonneg_left hl hK₂0
          have hK0 : (0 : ℝ) ≤ K₁ := by positivity
          have h2 : (Real.log L + K₂) * Real.log L ≤ (1 + K₂) * Real.log L ^ 2 := by linarith
          calc (K₁ : ℝ) * (Real.log L + K₂) * Real.log L = K₁ * ((Real.log L + K₂) * Real.log L) := by
                ring
            _ ≤ K₁ * ((1 + K₂) * Real.log L ^ 2) := mul_le_mul_of_nonneg_left h2 hK0
            _ = _ := by ring
        _ ≤ K₁ * (1 + K₂) * ((4 / ε ^ 2) * L ^ ε) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (4 * K₁ * (1 + K₂) / (ε ^ 2 * c₃)) * (c₃ * L ^ ε) := by field_simp
        _ ≤ L ^ ε * (c₃ * L ^ ε) := mul_le_mul_of_nonneg_right hLε (by positivity)
        _ = c₃ * L ^ (2 * ε) := by rw [hsplit]; ring
    have h := h65 X hX1 N₀ a r hrlog p hpinj hp
    have e : ∀ c : Fin r → ℕ, (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) =
        a % period (kOf κ X) ∧ ∀ i, digit (2 ^ n) (p i) = c i) =
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).filter
          (fun n => ∀ i, digit (2 ^ n) (p i) = c i) := by
      intro c
      rw [Finset.filter_filter]
    simp_rw [e] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (Nat.cast_nonneg _)
  set Cl := (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))
    with hCl
  set B := C' * Real.exp (-(c₄ * L ^ (2 * ε))) * Cl.card with hB
  have hB0 : 0 ≤ B := by positivity
  have hNc : (0 : ℝ) ≤ Cl.card := Nat.cast_nonneg _
  -- the moments
  have hmom : ∀ k < K₁, |∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) - Cl.card * (Λ ^ k / k.factorial)| ≤
      Cl.card * (δ / (3 * K₁)) := by
    intro k hk
    have h1 := run_count_compare (J := J) (t := t) (k := k) Cl hB0 (hr65 k hk)
    have hup : runE J t k ≤ Λ ^ k / k.factorial + μ ^ k / J :=
      runE_le (J := J) (t := t) (m := k) ht1 (by omega) hJ1
    have hlow : Λ ^ k / k.factorial - μ ^ k * (k * (t + k) + t) / J ≤ runE J t k :=
      runE_ge (J := J) (t := t) (m := k) ht1 (by omega)
    -- the error of the independent model
    have herr : |runE J t k - Λ ^ k / k.factorial| ≤ δ / (6 * K₁) := by
      have hμk : μ ^ k ≤ lam' ^ K₁ := by
        calc μ ^ k ≤ lam' ^ k := pow_le_pow_left₀ hμ0.le (le_trans hμ2 (le_max_left _ _)) k
          _ ≤ lam' ^ K₁ := pow_le_pow_right₀ (le_max_right _ _) hk.le
      have hnum : (k : ℝ) * (t + k) + t + 1 ≤ (K₁ + 1) * (Real.sqrt (J / lam₁) + K₁ + 1) := by
        have hk' : (k : ℝ) ≤ K₁ := by exact_mod_cast hk.le
        nlinarith [Real.sqrt_nonneg (J / lam₁), show (0 : ℝ) ≤ k by positivity,
          show (0 : ℝ) ≤ t by positivity]
      have hsq : Real.sqrt (J / lam₁) / J ≤ 1 / Real.sqrt lam₁ / Real.sqrt J := by
        rw [Real.sqrt_div (by positivity)]
        set sJ := Real.sqrt J with hsJdef
        have hs : sJ * sJ = J := Real.mul_self_sqrt (by positivity)
        have hsJ0 : 0 < sJ := Real.sqrt_pos.2 (by positivity)
        have hsl0 : 0 < Real.sqrt lam₁ := Real.sqrt_pos.2 hlam₁
        rw [← hs]
        apply le_of_eq
        field_simp
      have hJsqrt : T₁ ≤ Real.sqrt J := by
        have h1 : T₁ ^ 2 ≤ J := by
          have : (⌈T₁ ^ 2⌉₊ : ℝ) ≤ J := by exact_mod_cast (show ⌈T₁ ^ 2⌉₊ ≤ J by omega)
          linarith [Nat.le_ceil (T₁ ^ 2)]
        rcases le_or_gt T₁ 0 with h | h
        · exact h.trans (Real.sqrt_nonneg _)
        · rw [show T₁ = Real.sqrt (T₁ ^ 2) by rw [Real.sqrt_sq h.le]]
          exact Real.sqrt_le_sqrt h1
      have hsJ0 : 0 < Real.sqrt J := Real.sqrt_pos.2 (by positivity)
      have hbound : μ ^ k * (k * (t + k) + t + 1) / J ≤ δ / (6 * K₁) := by
        have hK1r : (1 : ℝ) ≤ K₁ := by exact_mod_cast (show 1 ≤ K₁ by omega)
        have hstep1 : (Real.sqrt (J / lam₁) + K₁ + 1) / J ≤ (1 / Real.sqrt lam₁ + K₁ + 1) / Real.sqrt J := by
          have hs1 : 1 ≤ Real.sqrt J := by rw [Real.one_le_sqrt]; exact hJr
          have hsle : Real.sqrt J ≤ J :=
            calc Real.sqrt J ≤ Real.sqrt J * Real.sqrt J :=
                  le_mul_of_one_le_right (Real.sqrt_nonneg _) hs1
              _ = J := Real.mul_self_sqrt (by positivity)
          rw [add_div, add_div, add_div, add_div]
          have e1 : ((K₁ : ℝ)) / J ≤ K₁ / Real.sqrt J :=
            div_le_div_of_nonneg_left (by positivity) hsJ0 hsle
          have e2 : (1 : ℝ) / J ≤ 1 / Real.sqrt J :=
            div_le_div_of_nonneg_left (by positivity) hsJ0 hsle
          linarith
        have hT : (1 / Real.sqrt lam₁ + K₁ + 1) / Real.sqrt J ≤ δ / (6 * K₁) / (lam' ^ K₁ * (K₁ + 1)) := by
          rw [div_le_div_iff₀ hsJ0 (by positivity)]
          have : T₁ = lam' ^ K₁ * (K₁ + 1) * (1 / Real.sqrt lam₁ + K₁ + 1) * (6 * K₁ / δ) := hT₁
          have hK0 : (K₁ : ℝ) ≠ 0 := by positivity
          have hδ0 : δ ≠ 0 := hδ.ne'
          have h1 := mul_le_mul_of_nonneg_left hJsqrt (show 0 ≤ δ / (6 * K₁) by positivity)
          have h2 : δ / (6 * K₁) * T₁ = (1 / Real.sqrt lam₁ + K₁ + 1) * (lam' ^ K₁ * (K₁ + 1)) := by
            rw [this]
            field_simp
          linarith
        calc μ ^ k * (k * (t + k) + t + 1) / J
            ≤ lam' ^ K₁ * ((K₁ + 1) * (Real.sqrt (J / lam₁) + K₁ + 1)) / J := by
              gcongr
          _ = lam' ^ K₁ * (K₁ + 1) * ((Real.sqrt (J / lam₁) + K₁ + 1) / J) := by ring
          _ ≤ lam' ^ K₁ * (K₁ + 1) * ((1 / Real.sqrt lam₁ + K₁ + 1) / Real.sqrt J) := by
              gcongr
          _ ≤ lam' ^ K₁ * (K₁ + 1) * (δ / (6 * K₁) / (lam' ^ K₁ * (K₁ + 1))) := by gcongr
          _ = δ / (6 * K₁) := by
              have hl0 : lam' ^ K₁ ≠ 0 :=
                pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
              field_simp
      rw [abs_le]
      constructor
      · have : μ ^ k * (k * (t + k) + t) / J ≤ μ ^ k * (k * (t + k) + t + 1) / J :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
        linarith
      · have h0 : (0 : ℝ) ≤ k * (t + k) + t := by positivity
        have : μ ^ k / J ≤ μ ^ k * (k * (t + k) + t + 1) / J :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith))
            (by positivity)
        linarith
    -- the class error
    have hcl : ((J + 1 : ℕ) : ℝ) ^ k * B ≤ Cl.card * (δ / (6 * K₁)) := by
      have hsmall : 2 ^ K₁ * C' * (J : ℝ) ^ K₁ * Real.exp (-(c₄ * L ^ (2 * ε))) ≤
          δ / (6 * K₁) := hX₂ X hX2
      have hJ2 : ((J + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ K₁ * (J : ℝ) ^ K₁ := by
        calc ((J + 1 : ℕ) : ℝ) ^ k ≤ (2 * J : ℝ) ^ k := by
              apply pow_le_pow_left₀ (by positivity)
              push_cast; linarith
          _ ≤ (2 * J : ℝ) ^ K₁ := pow_le_pow_right₀ (by linarith) hk.le
          _ = 2 ^ K₁ * (J : ℝ) ^ K₁ := by rw [mul_pow]
      calc ((J + 1 : ℕ) : ℝ) ^ k * B = ((J + 1 : ℕ) : ℝ) ^ k * (C' * Real.exp (-(c₄ * L ^ (2 * ε)))) * Cl.card := by
            rw [hB]; ring
        _ ≤ (2 ^ K₁ * (J : ℝ) ^ K₁) * (C' * Real.exp (-(c₄ * L ^ (2 * ε)))) * Cl.card := by gcongr
        _ = (2 ^ K₁ * C' * (J : ℝ) ^ K₁ * Real.exp (-(c₄ * L ^ (2 * ε)))) * Cl.card := by ring
        _ ≤ (δ / (6 * K₁)) * Cl.card := mul_le_mul_of_nonneg_right hsmall hNc
        _ = Cl.card * (δ / (6 * K₁)) := by ring
    have hsplit : ∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) - Cl.card * (Λ ^ k / k.factorial) =
        (∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) - Cl.card * runE J t k) +
          Cl.card * (runE J t k - Λ ^ k / k.factorial) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hNc]
    have := mul_le_mul_of_nonneg_left herr hNc
    have e3 : Cl.card * (δ / (3 * K₁)) = Cl.card * (δ / (6 * K₁)) + Cl.card * (δ / (6 * K₁)) := by
      field_simp; ring
    linarith
  -- the alternating sums
  have halt : ∀ K, K ≤ K₁ → |∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) -
      Cl.card * ∑ k ∈ range K, (-1 : ℝ) ^ k * (Λ ^ k / k.factorial)| ≤ Cl.card * (δ / 3) := by
    intro K hK
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ range K, |(-1 : ℝ) ^ k * ∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) -
          Cl.card * ((-1 : ℝ) ^ k * (Λ ^ k / k.factorial))|
        ≤ ∑ _k ∈ range K, Cl.card * (δ / (3 * K₁)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkK : k < K₁ := lt_of_lt_of_le (Finset.mem_range.1 hk) hK
          have e : (-1 : ℝ) ^ k * ∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) -
              Cl.card * ((-1 : ℝ) ^ k * (Λ ^ k / k.factorial)) =
              (-1 : ℝ) ^ k * (∑ n ∈ Cl, ((numStarts J t n).choose k : ℝ) - Cl.card * (Λ ^ k / k.factorial)) := by
            ring
          rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hmom k hkK
      _ = K * (Cl.card * (δ / (3 * K₁))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ K₁ * (Cl.card * (δ / (3 * K₁))) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
      _ = Cl.card * (δ / 3) := by
          have hK0 : (K₁ : ℝ) ≠ 0 := by exact_mod_cast (show K₁ ≠ 0 by omega)
          field_simp
  -- combine
  have hbonf := run_bonf (J := J) (t := t) Cl M
  have hA1 := alt_exp_bound hΛ0 (K := 2 * M + 1) (le_trans (div_le_div_of_nonneg_right hΛ2 (by positivity))
    (hKlam _ le_rfl))
  have hA2 := alt_exp_bound hΛ0 (K := 2 * M + 2) (le_trans (div_le_div_of_nonneg_right hΛ2 (by positivity))
    (hKlam _ (by omega)))
  have hr1 : 2 * (Λ ^ (2 * M + 1) / (2 * M + 1).factorial) ≤ δ / 3 :=
    le_trans (by gcongr) (hrem _ le_rfl)
  have hr2 : 2 * (Λ ^ (2 * M + 2) / (2 * M + 2).factorial) ≤ δ / 3 :=
    le_trans (by gcongr) (hrem _ (by omega))
  have hS1 := halt (2 * M + 1) (by omega)
  have hS2 := halt (2 * M + 2) le_rfl
  have hfilter : (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X) ∧
      ¬ HasZeroRun J t (winDigits J n)) = Cl.filter (fun n => numStarts J t n = 0) := by
    rw [hCl, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [noRun_iff_numStarts]
  rw [hfilter]
  rw [abs_le] at hA1 hA2 hS1 hS2 ⊢
  have m1 := mul_le_mul_of_nonneg_left hA1.2 hNc
  have m2 := mul_le_mul_of_nonneg_left hA1.1 hNc
  have m3 := mul_le_mul_of_nonneg_left hA2.2 hNc
  have m4 := mul_le_mul_of_nonneg_left hA2.1 hNc
  have m5 := mul_le_mul_of_nonneg_left hr1 hNc
  have m6 := mul_le_mul_of_nonneg_left hr2 hNc
  constructor
  · nlinarith [hbonf.1]
  · nlinarith [hbonf.2]

end ZeroFreePowers
