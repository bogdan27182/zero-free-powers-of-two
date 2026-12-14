import ZeroFreePowers.Sec6GaussLaw

/-!
# Corollary 6.6: the Gaussian limit

`classLaw κ ε X N₀ a` is the distribution of `(Y - Jp)/√(Jp(1-p))`, `p = 1/10`, for `n` uniform in
the class of `a` modulo `P_k` inside `[N₀, N₀ + X)`, where `Y` counts the zeros of `2^n` in the
remote window and `J = ⌊L^(3/2-ε)⌋`. `cor_6_6_gaussian`: along any sequence `X → ∞`, with any
choice of intervals and classes, these laws converge weakly to the standard Gaussian.
-/

namespace ZeroFreePowers

open Finset MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

/-- `C J^k exp(-c L^(2ε))` is eventually small. -/
lemma small_eventually {ε c C δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hc : 0 < c) (hδ : 0 < δ)
    (k : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      C * (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ k * Real.exp (-(c * L5 X ^ (2 * ε))) ≤ δ := by
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set e' := ε / (k + 1) with he'
  have he'0 : 0 < e' := by positivity
  set K := (2 / c) ^ ⌈3 / (4 * e')⌉₊ * (⌈3 / (4 * e')⌉₊).factorial with hK
  have hK0 : 0 ≤ K := by positivity
  set T := max 1 ((2 / c) * Real.log ((C' * K + 1) / δ)) with hT
  set Lt := max 1 (T ^ (1 / (2 * ε))) with hLt
  refine ⟨⌈(5 : ℝ) ^ Lt⌉₊, fun X hX => ?_⟩
  have hX5 : (5 : ℝ) ^ Lt ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.2 hX)
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  set L := L5 X with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLt'
  have hL0 : 0 ≤ L := by linarith
  have hUT : T ≤ L ^ (2 * ε) :=
    le_rpow_of_rpow_inv_le (by positivity) (le_trans zero_le_one (le_max_left _ _))
      (le_trans (le_max_right _ _) hLt')
  have h := pow_mul_exp_le (L := L ^ (k + 1)) (c := c) (ε := e') (one_le_pow₀ hL1) hc he'0
  have e1 : (L ^ (k + 1)) ^ (2 * e') = L ^ (2 * ε) := by
    rw [← Real.rpow_natCast L (k + 1), ← Real.rpow_mul hL0]
    congr 1
    rw [he']
    push_cast
    field_simp
  have e2 : (L ^ (k + 1)) ^ ((3 : ℝ) / 2) = (L ^ ((3 : ℝ) / 2)) ^ (k + 1) := by
    rw [← Real.rpow_natCast L (k + 1), ← Real.rpow_mul hL0, ← Real.rpow_natCast _ (k + 1),
      ← Real.rpow_mul hL0, mul_comm]
  rw [e1, e2] at h
  have hJ : (⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ k ≤ (L ^ ((3 : ℝ) / 2)) ^ (k + 1) := by
    have h1 : (⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ≤ L ^ ((3 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h2 : 1 ≤ L ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL1 (by norm_num)
    calc (⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ k ≤ (L ^ ((3 : ℝ) / 2)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
      _ ≤ (L ^ ((3 : ℝ) / 2)) ^ (k + 1) := pow_le_pow_right₀ h2 (Nat.le_succ k)
  have hlogT : Real.log ((C' * K + 1) / δ) ≤ c / 2 * L ^ (2 * ε) := by
    have : (2 / c) * Real.log ((C' * K + 1) / δ) ≤ L ^ (2 * ε) :=
      le_trans (le_max_right _ _) hUT
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
    linarith
  have hexp : Real.exp (-(c / 2 * L ^ (2 * ε))) ≤ δ / (C' * K + 1) := by
    calc Real.exp (-(c / 2 * L ^ (2 * ε))) ≤ Real.exp (-Real.log ((C' * K + 1) / δ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ / (C' * K + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hE0 : 0 ≤ Real.exp (-(c * L ^ (2 * ε))) := (Real.exp_pos _).le
  calc C * (⌊L ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ k * Real.exp (-(c * L ^ (2 * ε)))
      ≤ C' * ((L ^ ((3 : ℝ) / 2)) ^ (k + 1) * Real.exp (-(c * L ^ (2 * ε)))) := by
        rw [mul_assoc]
        exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hJ hE0) (by positivity)
          hC'0
    _ ≤ C' * (K * Real.exp (-(c / 2 * L ^ (2 * ε)))) := mul_le_mul_of_nonneg_left h hC'0
    _ ≤ C' * (K * (δ / (C' * K + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hK0) hC'0
    _ ≤ δ := by
        rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC'0 hK0]

/-- **The moments of the zero count are eventually close to the binomial ones.** -/
lemma moment_close {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      |∑ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X)),
          Ycen ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ n ^ k -
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card *
          binMom ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ k| ≤
      δ * ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨c, C, hc, X₁, h⟩ := cor_6_6 hκ0 hκ1 h64 hε0 hε1 k
  obtain ⟨X₂, h2⟩ := small_eventually (C := C) hε0 hε1 hc hδ k
  refine ⟨max X₁ X₂, fun X hX N₀ a => ?_⟩
  exact (h X (le_trans (le_max_left _ _) hX) N₀ a).trans
    (mul_le_mul_of_nonneg_right (h2 X (le_trans (le_max_right _ _) hX)) (Nat.cast_nonneg _))

/-- Every class is eventually nonempty. -/
lemma class_nonempty {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).Nonempty := by
  have hκ' : 0 < 1 - κ := by linarith
  refine ⟨⌈(8 : ℝ) ^ (1 / (1 - κ))⌉₊ + 1, fun X hX N₀ a => ?_⟩
  have hX8 : (8 : ℝ) ^ (1 / (1 - κ)) ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hXge1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXk : (8 : ℝ) ≤ (X : ℝ) ^ (1 - κ) := le_rpow_of_rpow_inv_le hκ' (by norm_num) hX8
  set P := period (kOf κ X) with hP
  have hP1 : 1 ≤ P := one_le_period _
  have hPle : (P : ℝ) ≤ 4 * (X : ℝ) ^ κ := period_le_rpow hκ0 hXge1
  have hX2P : 2 * (P : ℝ) ≤ X := by
    have e : (X : ℝ) = (X : ℝ) ^ (1 - κ) * (X : ℝ) ^ κ := by
      rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
    have hXκ : 0 ≤ (X : ℝ) ^ κ := by positivity
    nlinarith
  obtain ⟨n₀, M, -, -, hMl, hin, -⟩ := class_param (N₀ := N₀) (X := X) (a := a) (B₀ := 0) hP1
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hM : (1 : ℝ) ≤ M := by
    have : (2 : ℝ) ≤ X / P := by rw [le_div_iff₀ hPr]; linarith
    simp at hMl
    linarith
  have hM0 : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  exact ⟨n₀ + P * 0, hin 0 hM0⟩

/-- `J` is eventually large. -/
lemma J_large {ε : ℝ} (hε1 : ε < 1 / 2) (J₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → J₀ ≤ ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ := by
  set Lt := max 1 ((J₀ : ℝ) ^ (1 / ((3 : ℝ) / 2 - ε))) with hLt
  refine ⟨⌈(5 : ℝ) ^ Lt⌉₊, fun X hX => ?_⟩
  have hX5 : (5 : ℝ) ^ Lt ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.2 hX)
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  apply Nat.le_floor
  exact le_rpow_of_rpow_inv_le (by linarith) (Nat.cast_nonneg _) (le_trans (le_max_right _ _) hLt')

/-- The standardized number of zeros in the remote window. -/
noncomputable def Zst (J n : ℕ) : ℝ := Ycen J n / (3 / 10 * Real.sqrt J)

/-- A probability measure from a measure and a proof. -/
def mkPM (μ : Measure ℝ) (h : IsProbabilityMeasure μ) : ProbabilityMeasure ℝ := ⟨μ, h⟩

/-- The law of the standardized zero count on one class (a Dirac mass if the class is empty). -/
noncomputable def classLaw (κ ε : ℝ) (X N₀ a : ℕ) : ProbabilityMeasure ℝ :=
  if h : ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).Nonempty
  then mkPM (lawOn _ (Zst ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊)) (isProb_lawOn _ h)
  else mkPM (Measure.dirac 0) inferInstance

lemma classLaw_eq {κ ε : ℝ} {X N₀ a : ℕ}
    (h : ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).Nonempty) :
    ((classLaw κ ε X N₀ a : ProbabilityMeasure ℝ) : Measure ℝ) =
      lawOn ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X)))
        (Zst ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊) := by
  unfold classLaw
  simp only [dif_pos h]
  rfl

/-- The standard Gaussian distribution as a probability measure. -/
noncomputable def stdGauss : ProbabilityMeasure ℝ := mkPM (gaussianReal 0 1) inferInstance

set_option maxHeartbeats 4000000 in
/-- **The characteristic functions converge uniformly over intervals and classes.** -/
theorem charFun_classLaw_uniform {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      ‖charFun ((classLaw κ ε X N₀ a : ProbabilityMeasure ℝ) : Measure ℝ) t -
        Complex.exp (-(t : ℂ) ^ 2 / 2)‖ < ε' := by
  -- the order `K` of the Taylor expansion
  obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one (show 0 < ε' / 12 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set M := M₁ + ⌈t ^ 2 * Real.exp 1 ^ 2⌉₊ + 1 with hM
  set K := 2 * M with hK
  have hKeven : Even K := even_two_mul M
  have hK1 : 1 ≤ K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have htail : 4 * (t ^ 2 * Real.exp 1 ^ 2 / K) ^ M < ε' / 3 := by
    have hc : t ^ 2 * Real.exp 1 ^ 2 / K ≤ 1 / 2 := by
      rw [div_le_iff₀ hKr]
      have h1 : t ^ 2 * Real.exp 1 ^ 2 ≤ ⌈t ^ 2 * Real.exp 1 ^ 2⌉₊ := Nat.le_ceil _
      have h2 : ((⌈t ^ 2 * Real.exp 1 ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ M := by
        rw [hM]; push_cast; linarith [(Nat.cast_nonneg M₁ : (0 : ℝ) ≤ M₁)]
      have h3 : (K : ℝ) = 2 * M := by rw [hK]; push_cast; ring
      rw [h3]
      linarith
    have hc0 : 0 ≤ t ^ 2 * Real.exp 1 ^ 2 / K := by positivity
    calc 4 * (t ^ 2 * Real.exp 1 ^ 2 / K) ^ M ≤ 4 * (1 / 2) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc M) (by norm_num)
      _ ≤ 4 * (1 / 2) ^ M₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (by norm_num)
      _ < 4 * (ε' / 12) := by linarith
      _ = ε' / 3 := by ring
  -- the moment tolerance
  set η := ε' / (3 * Real.exp |t| + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηt : η * Real.exp |t| < ε' / 3 := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos |t|]
  set δ := η / (10 / 3) ^ K with hδ
  have hδ0 : 0 < δ := by positivity
  have hmc : ∀ k, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      |∑ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X)),
          Ycen ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ n ^ k -
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card *
          binMom ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ k| ≤
      δ * ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card :=
    fun k => moment_close hκ0 hκ1 h64 hε0 hε1 k hδ0
  choose Xk hXk using hmc
  set Xm := (range (K + 1)).sup Xk with hXm
  -- the independent model
  have hclt := bin_clt t
  rw [Metric.tendsto_atTop] at hclt
  obtain ⟨J₁, hJ₁⟩ := hclt (ε' / 3) (by positivity)
  obtain ⟨X₂, hX₂⟩ := J_large hε1 (max J₁ (⌈(K : ℝ) / (9 / 100)⌉₊ + 1))
  obtain ⟨X₃, hX₃⟩ := class_nonempty hκ0 hκ1
  refine ⟨max Xm (max X₂ X₃), fun X hXbig N₀ a => ?_⟩
  set C := (Ico N₀ (N₀ + X)).filter
    (fun n => n % period (kOf κ X) = a % period (kOf κ X)) with hC
  have hCne : C.Nonempty := hX₃ X (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hXbig)
    N₀ a
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
  set J := ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ with hJ
  have hJbig := hX₂ X (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hXbig)
  have hJJ₁ : J₁ ≤ J := le_trans (le_max_left _ _) hJbig
  have hJK : (K : ℝ) ≤ 9 / 100 * J := by
    have h1 : (⌈(K : ℝ) / (9 / 100)⌉₊ : ℝ) + 1 ≤ J := by
      exact_mod_cast le_trans (le_max_right _ _) hJbig
    have h2 : (K : ℝ) / (9 / 100) ≤ ⌈(K : ℝ) / (9 / 100)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by norm_num)] at h2
    nlinarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have h1 : (⌈(K : ℝ) / (9 / 100)⌉₊ : ℝ) + 1 ≤ J := by
      exact_mod_cast le_trans (le_max_right _ _) hJbig
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈(K : ℝ) / (9 / 100)⌉₊)]
  set D := 3 / 10 * Real.sqrt J with hD
  have hsqrt : 1 ≤ Real.sqrt J := by rw [Real.one_le_sqrt]; exact hJ1
  have hD3 : 3 / 10 ≤ D := by rw [hD]; nlinarith
  have hDpos : 0 < D := by linarith
  set B := Fintype.piFinset (fun _ : Fin J => range 10) with hB
  have hBcard : (B.card : ℝ) = 10 ^ J := by
    rw [hB, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
    push_cast
    ring
  -- the law of the class
  have hlaw : ((classLaw κ ε X N₀ a : ProbabilityMeasure ℝ) : Measure ℝ) =
      lawOn C (Zst J) := by
    rw [classLaw_eq (κ := κ) (ε := ε) (X := X) (N₀ := N₀) (a := a) hCne]
  rw [hlaw, charFun_lawOn]
  -- the moments
  have hmom : ∀ k ≤ K, |(1 / C.card : ℝ) * ∑ n ∈ C, Zst J n ^ k -
      (1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ k| ≤ η := by
    intro k hk
    have hXk' : Xk k ≤ X :=
      le_trans (Finset.le_sup (f := Xk) (Finset.mem_range.2 (by omega)))
        (le_trans (le_max_left _ _) hXbig)
    have h1 := hXk k X hXk' N₀ a
    have e1 : (1 / C.card : ℝ) * ∑ n ∈ C, Zst J n ^ k -
        (1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ k =
        ((∑ n ∈ C, Ycen J n ^ k - C.card * binMom J k) / C.card) / D ^ k := by
      unfold Zst binMom
      rw [hBcard]
      simp_rw [div_pow]
      rw [← Finset.sum_div, ← Finset.sum_div]
      field_simp
      ring
    rw [e1, abs_div, abs_div, abs_of_pos (pow_pos hDpos k), abs_of_pos hCpos]
    have hDk : (3 / 10 : ℝ) ^ k ≤ D ^ k := pow_le_pow_left₀ (by norm_num) hD3 k
    have h103 : (10 / 3 : ℝ) ^ k ≤ (10 / 3) ^ K := pow_le_pow_right₀ (by norm_num) hk
    calc |∑ n ∈ C, Ycen J n ^ k - C.card * binMom J k| / C.card / D ^ k
        ≤ δ * C.card / C.card / D ^ k := by
          gcongr
    _ = δ / D ^ k := by field_simp
    _ ≤ δ / (3 / 10) ^ k := div_le_div_of_nonneg_left hδ0.le (by positivity) hDk
    _ = δ * (10 / 3) ^ k := by rw [div_eq_mul_inv, ← inv_pow]; norm_num
    _ ≤ δ * (10 / 3) ^ K := mul_le_mul_of_nonneg_left h103 hδ0.le
    _ = η := by rw [hδ]; field_simp
  have hcmp := charfun_compare C B (Zst J) (fun w => (∑ s, gz (w s)) / D) hKeven
    (η := η) (fun k hk => hmom k hk) t
  have hbin := charfun_bin J t
  rw [← hD] at hbin
  rw [hbin] at hcmp
  -- the `K`-th moment of the independent model
  have hmK : (1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ K ≤
      2 * K.factorial * Real.exp K / (K : ℝ) ^ M := by
    have hbm := binMom_le (J := J) hKeven hK1 hJK
    have e1 : (1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ K = binMom J K / D ^ K := by
      unfold binMom
      rw [hBcard]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      ring
    have hDK : D ^ K = (9 / 100 * J) ^ M := by
      rw [hK, pow_mul, hD, mul_pow, Real.sq_sqrt (by linarith)]
      norm_num
    have hK2 : K / 2 = M := by omega
    rw [e1, hDK]
    rw [hK2] at hbm
    have hJpos : (0 : ℝ) < 9 / 100 * J := by linarith
    calc binMom J K / (9 / 100 * J) ^ M
        ≤ 2 * K.factorial * Real.exp K * (9 / 100 * J / K) ^ M / (9 / 100 * J) ^ M :=
          div_le_div_of_nonneg_right hbm (by positivity)
      _ = 2 * K.factorial * Real.exp K / (K : ℝ) ^ M := by
          rw [div_pow]
          field_simp
  have htail' : |t| ^ K / K.factorial *
      (2 * ((1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ K)) ≤
      4 * (t ^ 2 * Real.exp 1 ^ 2 / K) ^ M := by
    have hf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    calc |t| ^ K / K.factorial * (2 * ((1 / B.card : ℝ) * ∑ w ∈ B, ((∑ s, gz (w s)) / D) ^ K))
        ≤ |t| ^ K / K.factorial * (2 * (2 * K.factorial * Real.exp K / (K : ℝ) ^ M)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (t ^ 2 * Real.exp 1 ^ 2 / K) ^ M := by
          have e1 : |t| ^ K = (t ^ 2) ^ M := by rw [hK, pow_mul, sq_abs]
          have e2 : Real.exp K = (Real.exp 1 ^ 2) ^ M := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hK]
            congr 1
            push_cast
            ring
          rw [e1, e2, div_pow, mul_pow]
          field_simp
          ring
  -- combine
  have hφB := hJ₁ J hJJ₁
  rw [dist_eq_norm] at hφB
  have hφC : ‖(1 / C.card : ℂ) * ∑ n ∈ C, Complex.exp (t * Zst J n * I) -
      (charFun digitLaw ((Real.sqrt J)⁻¹ * t)) ^ J‖ < 2 * (ε' / 3) := by
    have := hcmp
    linarith
  calc ‖(1 / C.card : ℂ) * ∑ n ∈ C, Complex.exp (t * Zst J n * I) - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
      ≤ ‖(1 / C.card : ℂ) * ∑ n ∈ C, Complex.exp (t * Zst J n * I) -
          (charFun digitLaw ((Real.sqrt J)⁻¹ * t)) ^ J‖ +
        ‖(charFun digitLaw ((Real.sqrt J)⁻¹ * t)) ^ J - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 2 * (ε' / 3) + ε' / 3 := add_lt_add hφC hφB
    _ = ε' := by ring


/-- **Corollary 6.6, the Gaussian limit**, from Lemma 6.4: along any sequence `X → ∞`, with any
choice of intervals and classes. -/
theorem cor_6_6_gaussian {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (Xs N₀s as : ℕ → ℕ) (hX : Tendsto Xs atTop atTop) :
    Tendsto (fun j => classLaw κ ε (Xs j) (N₀s j) (as j)) atTop (𝓝 stdGauss) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hgt : charFun ((stdGauss : ProbabilityMeasure ℝ) : Measure ℝ) t =
      Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    show charFun (gaussianReal 0 1) t = _
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hgt, Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨X₀, hX₀⟩ := charFun_classLaw_uniform hκ0 hκ1 h64 hε0 hε1 t hε'
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((tendsto_atTop.1 hX) X₀)
  refine ⟨j₀, fun j hj => ?_⟩
  rw [dist_eq_norm]
  exact hX₀ (Xs j) (hj₀ j hj) (N₀s j) (as j)

end ZeroFreePowers
