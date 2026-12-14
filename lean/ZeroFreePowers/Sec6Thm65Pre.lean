import ZeroFreePowers.Sec6JointD
import ZeroFreePowers.Sec6Cor62

/-!
# Theorem 6.5, part F: from one progression to the class, and the numerical estimates

* `class_reduce`: the class of exponents is the progression `n₀ + P h`, `h < M`, together with at
  most `B₀/P + 1` exponents below `B₀`.
* `big_of`: `40 t + 8 r + 1 ≤ J` implies `(r · 25^t · 10^J)² < 5^(3J)`.
* `analytic_65`: the explicit bound for the total error, summed over the `10^r` digit words.
-/

namespace ZeroFreePowers

open Finset

/-- The digit words partition any set of exponents. -/
lemma sum_card_fiber {r : ℕ} (p : Fin r → ℕ) (S : Finset ℕ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
      ((S.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) = S.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := S)
    (t := Fintype.piFinset (fun _ : Fin r => range 10))
    (f := fun n => fun i => digit (2 ^ n) (p i)) (by
      intro n _
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      exact Nat.mod_lt _ (by norm_num))
  rw [h]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  congr 2
  apply Finset.filter_congr
  intro n _
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma card_piFinset_ten (r : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r => range 10)).card : ℝ) = 10 ^ r := by
  rw [Fintype.card_piFinset]
  simp

/-- **From the class to one progression.** -/
lemma class_reduce {N₀ X P a B₀ n₀ M r : ℕ} (hP : 1 ≤ P) (p : Fin r → ℕ)
    (hin : ∀ h < M, n₀ + P * h ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P))
    (hall : ∀ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P), B₀ ≤ n →
      ∃ h < M, n = n₀ + P * h)
    (hB : B₀ ≤ n₀) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
      |(((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
          ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) -
        ((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P)).card / 10 ^ r| ≤
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
          M / 10 ^ r| + 2 * (B₀ / P + 1) := by
  classical
  set C := (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P) with hC
  set Clow := C.filter (fun n => n < B₀) with hClow
  set g : ℕ → ℕ := fun h => n₀ + P * h with hg
  have hginj : Function.Injective g := by
    intro h h' e
    simp only [hg] at e
    exact Nat.eq_of_mul_eq_mul_left (show 0 < P by omega) (by omega)
  have hhigh : C.filter (fun n => ¬ n < B₀) = (range M).image g := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hn, hnB⟩
      obtain ⟨h, hh, rfl⟩ := hall n hn (by omega)
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨hin h hh, by simp only [hg]; omega⟩
  have hCcard : (C.card : ℝ) = Clow.card + M := by
    have e := Finset.card_filter_add_card_filter_not (s := C) (fun n => n < B₀)
    rw [hhigh, Finset.card_image_of_injective _ hginj, Finset.card_range] at e
    rw [← e]
    push_cast
    ring
  have hsplit : ∀ c : Fin r → ℕ, (((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
      ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) =
      (Clow.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card +
      ((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card := by
    intro c
    have e1 : (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ ∀ i, digit (2 ^ n) (p i) = c i) =
        C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i) := by
      rw [hC, Finset.filter_filter]
    have e2 := Finset.card_filter_add_card_filter_not
      (s := C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)) (fun n => n < B₀)
    have e3 : (C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).filter (fun n => n < B₀) =
        Clow.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i) := by
      ext n
      simp only [hClow, Finset.mem_filter]
      tauto
    have e4 : (C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).filter (fun n => ¬ n < B₀) =
        ((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).image g := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn, hd⟩, hnB⟩
        obtain ⟨h, hh, rfl⟩ := hall n hn (by omega)
        exact ⟨h, ⟨hh, hd⟩, rfl⟩
      · rintro ⟨h, ⟨hh, hd⟩, rfl⟩
        exact ⟨⟨hin h hh, hd⟩, by simp only [hg]; omega⟩
    rw [e3, e4, Finset.card_image_of_injective _ hginj] at e2
    rw [e1, ← e2]
    push_cast
    ring
  have hlow : (Clow.card : ℝ) ≤ B₀ / P + 1 := by
    have := card_class_below_le (N₀ := N₀) (X := X) (a := a) (B₀ := B₀) hP
    have e : (Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧ n < B₀) = Clow := by
      rw [hClow, hC, Finset.filter_filter]
    rwa [e] at this
  have hfib := sum_card_fiber p Clow
  have h10 : (0 : ℝ) < 10 ^ r := by positivity
  calc ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |(((Ico N₀ (N₀ + X)).filter (fun n => n % P = a % P ∧
          ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ r|
      ≤ ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        (|(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
          M / 10 ^ r| + ((Clow.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card +
            Clow.card / 10 ^ r)) := by
        apply Finset.sum_le_sum
        intro c _
        rw [hsplit c, hCcard]
        have e : ((Clow.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) +
            ((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card -
            (Clow.card + M) / 10 ^ r =
            (((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card -
              M / 10 ^ r) + ((Clow.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card -
                Clow.card / 10 ^ r) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    _ = ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |(((range M).filter (fun h => ∀ i, digit (2 ^ (n₀ + P * h)) (p i) = c i)).card : ℝ) -
          M / 10 ^ r| + 2 * Clow.card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hfib, Finset.sum_const, nsmul_eq_mul,
          card_piFinset_ten]
        have e : (10 : ℝ) ^ r * ((Clow.card : ℝ) / 10 ^ r) = Clow.card := by field_simp
        rw [e]
        ring
    _ ≤ _ := by linarith

/-- The size condition for the frequencies. -/
lemma big_of {r t J : ℕ} (h : 40 * t + 8 * r + 1 ≤ J) :
    ((r * 25 ^ t * 10 ^ J : ℕ) : ℤ) ^ 2 < 5 ^ (3 * J) := by
  obtain ⟨e, rfl⟩ : ∃ e, J = 40 * t + 8 * r + (1 + e) := ⟨J - (40 * t + 8 * r + 1), by omega⟩
  have hr : r ^ 2 ≤ 4 ^ r := by
    have := Nat.lt_two_pow_self (n := r)
    calc r ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : (25 ^ t) ^ 2 * 4 ^ (40 * t) ≤ 5 ^ (40 * t) := by
    rw [← pow_mul, pow_mul 4, pow_mul 5, mul_comm t 2, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) t
  have h2 : r ^ 2 * 4 ^ (8 * r) ≤ 5 ^ (8 * r) := by
    calc r ^ 2 * 4 ^ (8 * r) ≤ 4 ^ r * 4 ^ (8 * r) := Nat.mul_le_mul_right _ hr
      _ = (4 ^ 9) ^ r := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ (5 ^ 8) ^ r := Nat.pow_le_pow_left (by norm_num) r
      _ = 5 ^ (8 * r) := by rw [← pow_mul, mul_comm]
  have h3 : 4 ^ (1 + e) < 5 ^ (1 + e) := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have key : (r * 25 ^ t * 10 ^ (40 * t + 8 * r + (1 + e))) ^ 2 <
      5 ^ (3 * (40 * t + 8 * r + (1 + e))) := by
    set J := 40 * t + 8 * r + (1 + e) with hJ
    have e10 : (10 ^ J) ^ 2 = 4 ^ J * 25 ^ J := by
      rw [← pow_mul, mul_comm J 2, pow_mul, ← mul_pow]; norm_num
    have e5 : 5 ^ (3 * J) = 5 ^ J * 25 ^ J := by
      rw [show 3 * J = J + 2 * J by ring, pow_add, pow_mul]; norm_num
    have e4 : 4 ^ J = 4 ^ (40 * t) * 4 ^ (8 * r) * 4 ^ (1 + e) := by
      rw [hJ, pow_add, pow_add]
    have e5' : 5 ^ J = 5 ^ (40 * t) * 5 ^ (8 * r) * 5 ^ (1 + e) := by
      rw [hJ, pow_add, pow_add]
    have h25 : 0 < 25 ^ J := by positivity
    calc (r * 25 ^ t * 10 ^ J) ^ 2 = ((25 ^ t) ^ 2 * 4 ^ (40 * t)) * (r ^ 2 * 4 ^ (8 * r)) *
          4 ^ (1 + e) * 25 ^ J := by
          rw [mul_pow, mul_pow, e10, e4]; ring
      _ < 5 ^ (40 * t) * 5 ^ (8 * r) * 5 ^ (1 + e) * 25 ^ J := by
          apply Nat.mul_lt_mul_of_pos_right _ h25
          calc ((25 ^ t) ^ 2 * 4 ^ (40 * t)) * (r ^ 2 * 4 ^ (8 * r)) * 4 ^ (1 + e)
              ≤ 5 ^ (40 * t) * 5 ^ (8 * r) * 4 ^ (1 + e) := by gcongr
            _ < 5 ^ (40 * t) * 5 ^ (8 * r) * 5 ^ (1 + e) :=
                Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = 5 ^ (3 * J) := by rw [e5, e5']
  exact_mod_cast key

lemma ten_pow_le_exp (r : ℕ) : (10 : ℝ) ^ r ≤ Real.exp (3 * r) := by
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : (10 : ℝ) ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  calc (10 : ℝ) ^ r ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) h r
    _ = Real.exp (3 * r) := by rw [← Real.exp_nat_mul, mul_comm]

lemma exp_le_five_pow (t : ℕ) : Real.exp t ≤ (5 : ℝ) ^ t := by
  have h : Real.exp 1 ≤ 5 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp t = Real.exp 1 ^ t := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 5 ^ t := pow_le_pow_left₀ (Real.exp_pos 1).le h t

lemma inv_five_pow_le (t : ℕ) : 1 / (5 : ℝ) ^ t ≤ Real.exp (-t) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (exp_le_five_pow t)

lemma fifth_pow_le (n : ℕ) : (1 / 5 : ℝ) ^ n ≤ Real.exp (-n) := by
  rw [one_div_pow]
  exact inv_five_pow_le n

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

lemma two_fifths_pow_le (J : ℕ) : (2 / 5 : ℝ) ^ J ≤ Real.exp (-(J / 2)) := by
  have h : (2 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp (1 / 2) ≤ 5 / 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    norm_num
    linarith
  calc (2 / 5 : ℝ) ^ J ≤ Real.exp (-(1 / 2)) ^ J := pow_le_pow_left₀ (by norm_num) h J
    _ = Real.exp (-(J / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma log_25_le : Real.log 25 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (25 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4

/-- The exponential bookkeeping: `exp(a) · (K exp(b)) ≤ K exp(-(m/4) U)` when `a + b ≤ -(m/4) U`. -/
lemma exp_mul_le {a b s K : ℝ} (hK : 0 ≤ K) (h : a + b ≤ s) :
    Real.exp a * (K * Real.exp b) ≤ K * Real.exp s := by
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hK

set_option maxHeartbeats 1000000 in
/-- **The numerical estimate.** -/
lemma analytic_65 {L ε c₀ C₀ : ℝ} {r J t : ℕ} (hε0 : 0 < ε) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hUL : L ^ (2 * ε) ≤ L)
    (hr : (r : ℝ) * Real.log L ≤ min c₀ (1 / 2) / 16 * L ^ (2 * ε))
    (hJ1 : 1 ≤ J) (hJU : L ^ (2 * ε) - 1 ≤ J) (hJL : (J : ℝ) ≤ L ^ ((3 : ℝ) / 2))
    (ht1 : L ^ (2 * ε) / 4 - 1 ≤ t) (ht2 : (t : ℝ) ≤ L ^ (2 * ε) / 4) :
    (10 : ℝ) ^ r * (28 * r / 5 ^ t +
        4 * r * ((1 + 4 * J) * (2 * (C₀ * Real.exp (-(c₀ * L ^ (2 * ε)))) + (1 / 5 : ℝ) ^ (J / 2))) +
        (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * (C₀ * Real.exp (-(c₀ * L ^ (2 * ε)))) +
        10 ^ J / 5 ^ (2 * J)) ≤
      (28 * Real.exp 1 + 20 * (2 * C₀ + Real.exp 1) *
          ((2 / min c₀ (1 / 2)) ^ ⌈3 / (4 * ε)⌉₊ * (⌈3 / (4 * ε)⌉₊).factorial) + C₀ + 2) *
        Real.exp (-(min c₀ (1 / 2) / 4 * L ^ (2 * ε))) := by
  have hg := pow_mul_exp_le hL (lt_min hc₀ (by norm_num : (0 : ℝ) < 1 / 2)) hε0
  set U := L ^ (2 * ε) with hU
  set m := min c₀ (1 / 2) with hm
  set Kc := (2 / m) ^ ⌈3 / (4 * ε)⌉₊ * (⌈3 / (4 * ε)⌉₊).factorial with hKc
  set β := C₀ * Real.exp (-(c₀ * U)) with hβ
  have hm0 : 0 < m := lt_min hc₀ (by norm_num)
  have hmc : m ≤ c₀ := min_le_left _ _
  have hm2 : m ≤ 1 / 2 := min_le_right _ _
  have hU1 : 1 ≤ U := Real.one_le_rpow hL (by positivity)
  have hKc0 : 0 ≤ Kc := by positivity
  have he1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hmU2 : m * U ≤ 1 / 2 * U := mul_le_mul_of_nonneg_right hm2 hU0
  have hmUc : m * U ≤ c₀ * U := mul_le_mul_of_nonneg_right hmc hU0
  have hmU0 : 0 ≤ m * U := mul_nonneg hm0.le hU0
  have hβ0 : 0 ≤ β := by positivity
  set c₃ := m / 16 with hc₃
  have hrU : (r : ℝ) ≤ c₃ * U := by
    have : (r : ℝ) ≤ r * Real.log L := le_mul_of_one_le_right (Nat.cast_nonneg r) hlog
    linarith
  -- the pieces
  have ha : (10 : ℝ) ^ r ≤ Real.exp (3 * (c₃ * U)) :=
    (ten_pow_le_exp r).trans (Real.exp_le_exp.2 (by linarith))
  have hb : (r : ℝ) ≤ Real.exp (c₃ * U) := by
    have := Real.add_one_le_exp (c₃ * U); linarith
  have hc : 1 / (5 : ℝ) ^ t ≤ Real.exp 1 * Real.exp (-(U / 4)) := by
    rw [← Real.exp_add]
    exact (inv_five_pow_le t).trans (Real.exp_le_exp.2 (by linarith))
  have hd : (1 / 5 : ℝ) ^ (J / 2) ≤ Real.exp 1 * Real.exp (-(U / 2)) := by
    rw [← Real.exp_add]
    refine (fifth_pow_le (J / 2)).trans (Real.exp_le_exp.2 ?_)
    have : (J : ℝ) ≤ 2 * ((J / 2 : ℕ) : ℝ) + 1 := by
      have h' : J ≤ 2 * (J / 2) + 1 := by omega
      exact_mod_cast h'
    linarith
  have he : (10 : ℝ) ^ J / 5 ^ (2 * J) ≤ 2 * Real.exp (-(U / 2)) := by
    have e1 : (10 : ℝ) ^ J / 5 ^ (2 * J) = (2 / 5) ^ J := by
      rw [pow_mul, ← div_pow]; norm_num
    rw [e1]
    refine (two_fifths_pow_le J).trans ?_
    calc Real.exp (-(J / 2)) ≤ Real.exp (1 / 2 + -(U / 2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (1 / 2) * Real.exp (-(U / 2)) := Real.exp_add _ _
      _ ≤ 2 * Real.exp (-(U / 2)) :=
          mul_le_mul_of_nonneg_right exp_half_le_two (Real.exp_pos _).le
  have hf : (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r ≤ Real.exp (4 * (c₃ * U)) := by
    have hlog25 : Real.log ((25 ^ t : ℕ) : ℝ) ≤ U := by
      push_cast
      rw [Real.log_pow]
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have := mul_le_mul_of_nonneg_left log_25_le ht0
      linarith
    have hL2 : 2 ≤ L := by
      have h := Real.exp_le_exp.2 hlog
      rw [Real.exp_log (by linarith)] at h
      linarith [Real.exp_one_gt_d9]
    have hL3 : (8 : ℝ) ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
      norm_num at this
      linarith
    have h4 : 8 * L ≤ L ^ 4 := by
      have := mul_le_mul_of_nonneg_left hL3 (show (0 : ℝ) ≤ L by linarith)
      calc 8 * L = L * 8 := by ring
        _ ≤ L * L ^ 3 := this
        _ = L ^ 4 := by ring
    have hbase : 4 * (1 + Real.log (25 ^ t : ℕ)) ≤ L ^ 4 := by linarith
    have hpos : 0 ≤ 4 * (1 + Real.log (25 ^ t : ℕ)) := by
      have : 0 ≤ Real.log ((25 ^ t : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
      linarith
    calc (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r ≤ (L ^ 4) ^ r := pow_le_pow_left₀ hpos hbase r
      _ = Real.exp (4 * (r * Real.log L)) := by
          rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (4 * (c₃ * U)) := Real.exp_le_exp.2 (by linarith)
  have hJexp : (J : ℝ) * Real.exp (-(m * U)) ≤ Kc * Real.exp (-(m / 2 * U)) :=
    (mul_le_mul_of_nonneg_right hJL (Real.exp_pos _).le).trans hg
  -- the four bounds
  have hs : 2 * β + (1 / 5 : ℝ) ^ (J / 2) ≤ (2 * C₀ + Real.exp 1) * Real.exp (-(m * U)) := by
    have h1 : β ≤ C₀ * Real.exp (-(m * U)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC₀
    have h2 : Real.exp (-(U / 2)) ≤ Real.exp (-(m * U)) := Real.exp_le_exp.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 he1.le
    linarith
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hB1 : 28 * (r : ℝ) / 5 ^ t ≤ 28 * Real.exp 1 * (Real.exp (c₃ * U) * Real.exp (-(U / 4))) := by
    have e : 28 * (r : ℝ) / 5 ^ t = 28 * (r * (1 / 5 ^ t)) := by ring
    rw [e]
    have := mul_le_mul hb hc (by positivity) (Real.exp_pos _).le
    calc 28 * ((r : ℝ) * (1 / 5 ^ t)) ≤ 28 * (Real.exp (c₃ * U) *
          (Real.exp 1 * Real.exp (-(U / 4)))) := by linarith
      _ = _ := by ring
  have hB2 : 4 * (r : ℝ) * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) ≤
      20 * (2 * C₀ + Real.exp 1) * Kc * (Real.exp (c₃ * U) * Real.exp (-(m / 2 * U))) := by
    have hs0 : 0 ≤ 2 * β + (1 / 5 : ℝ) ^ (J / 2) := by positivity
    have h1 : (1 + 4 * (J : ℝ)) * (2 * β + (1 / 5 : ℝ) ^ (J / 2)) ≤
        5 * (2 * C₀ + Real.exp 1) * Kc * Real.exp (-(m / 2 * U)) := by
      calc (1 + 4 * (J : ℝ)) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))
          ≤ (5 * J) * ((2 * C₀ + Real.exp 1) * Real.exp (-(m * U))) :=
            mul_le_mul (by linarith) hs hs0 (by positivity)
        _ = 5 * (2 * C₀ + Real.exp 1) * (J * Real.exp (-(m * U))) := by ring
        _ ≤ 5 * (2 * C₀ + Real.exp 1) * (Kc * Real.exp (-(m / 2 * U))) :=
            mul_le_mul_of_nonneg_left hJexp (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul hb h1 (by positivity) (Real.exp_pos _).le
    calc 4 * (r : ℝ) * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2)))
        = 4 * ((r : ℝ) * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2)))) := by ring
      _ ≤ 4 * (Real.exp (c₃ * U) * (5 * (2 * C₀ + Real.exp 1) * Kc * Real.exp (-(m / 2 * U)))) := by
          linarith
      _ = _ := by ring
  have hB3 : (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β ≤ C₀ * (Real.exp (4 * (c₃ * U)) *
      Real.exp (-(c₀ * U))) := by
    have := mul_le_mul_of_nonneg_right hf hβ0
    calc _ ≤ Real.exp (4 * (c₃ * U)) * β := this
      _ = _ := by rw [hβ]; ring
  -- combine
  have hT0 : 0 ≤ 28 * (r : ℝ) / 5 ^ t +
      4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
      (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ J / 5 ^ (2 * J) := by
    have : 0 ≤ (4 * (1 + Real.log (25 ^ t : ℕ))) := by
      have : 0 ≤ Real.log ((25 ^ t : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
      linarith
    positivity
  have hsum := add_le_add (add_le_add (add_le_add hB1 hB2) hB3) he
  calc (10 : ℝ) ^ r * (28 * r / 5 ^ t +
        4 * r * ((1 + 4 * J) * (2 * β + (1 / 5 : ℝ) ^ (J / 2))) +
        (4 * (1 + Real.log (25 ^ t : ℕ))) ^ r * β + 10 ^ J / 5 ^ (2 * J))
      ≤ Real.exp (3 * (c₃ * U)) * (28 * Real.exp 1 * (Real.exp (c₃ * U) * Real.exp (-(U / 4))) +
          20 * (2 * C₀ + Real.exp 1) * Kc * (Real.exp (c₃ * U) * Real.exp (-(m / 2 * U))) +
          C₀ * (Real.exp (4 * (c₃ * U)) * Real.exp (-(c₀ * U))) +
          2 * Real.exp (-(U / 2))) := mul_le_mul ha hsum hT0 (Real.exp_pos _).le
    _ = Real.exp (3 * (c₃ * U)) * (28 * Real.exp 1 * Real.exp (c₃ * U + -(U / 4))) +
        Real.exp (3 * (c₃ * U)) * (20 * (2 * C₀ + Real.exp 1) * Kc *
          Real.exp (c₃ * U + -(m / 2 * U))) +
        Real.exp (3 * (c₃ * U)) * (C₀ * Real.exp (4 * (c₃ * U) + -(c₀ * U))) +
        Real.exp (3 * (c₃ * U)) * (2 * Real.exp (-(U / 2))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 28 * Real.exp 1 * Real.exp (-(m / 4 * U)) +
        20 * (2 * C₀ + Real.exp 1) * Kc * Real.exp (-(m / 4 * U)) +
        C₀ * Real.exp (-(m / 4 * U)) + 2 * Real.exp (-(m / 4 * U)) := by
        have q1 := exp_mul_le (a := 3 * (c₃ * U)) (b := c₃ * U + -(U / 4)) (s := -(m / 4 * U))
          (K := 28 * Real.exp 1) (by positivity) (by rw [hc₃]; linarith)
        have q2 := exp_mul_le (a := 3 * (c₃ * U)) (b := c₃ * U + -(m / 2 * U)) (s := -(m / 4 * U))
          (K := 20 * (2 * C₀ + Real.exp 1) * Kc) (by positivity) (by rw [hc₃]; linarith)
        have q3 := exp_mul_le (a := 3 * (c₃ * U)) (b := 4 * (c₃ * U) + -(c₀ * U))
          (s := -(m / 4 * U)) (K := C₀) hC₀ (by rw [hc₃]; linarith)
        have q4 := exp_mul_le (a := 3 * (c₃ * U)) (b := -(U / 2)) (s := -(m / 4 * U))
          (K := 2) (by norm_num) (by rw [hc₃]; linarith)
        linarith
    _ = _ := by ring

end ZeroFreePowers
