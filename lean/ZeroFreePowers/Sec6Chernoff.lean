import ZeroFreePowers.Sec6Fourier

/-!
# Section 6: word counts in blocks of independent digits

For `y < 10^m`, `blockCount d w y N` counts the starts `p < N` with `(y / 10^p) mod 10^d = w`.
`block_tail`: if `N + d - 1 ≤ m`, the number of `y < 10^m` with
`|blockCount - N/10^d| > θ N` is at most `2 d 10^m exp(-θ² ⌊N/d⌋ / 4)`.

This is the exponential concentration used in the paper (there via the bounded-differences
inequality). The starts are split into `d` classes modulo `d`; within one class the windows are
disjoint, the moment generating function is an exact product (`mgf_class`), and the Chernoff bound
follows from `e^λ ≤ 1 + λ + λ²` for `|λ| ≤ 1`.
-/

namespace ZeroFreePowers

open Finset

/-- The occurrences of the `d`-digit word `w` at the starts `p < N` of `y`. -/
def blockCount (d w y N : ℕ) : ℕ := ((range N).filter (fun p => y / 10 ^ p % 10 ^ d = w)).card

/-- The occurrences at the starts `i + d l`, `l < n`. -/
def classCount (d w y i n : ℕ) : ℕ :=
  ((range n).filter (fun l => y / 10 ^ (i + d * l) % 10 ^ d = w)).card

lemma card_filter_range_succ' (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (n + 1)).filter P).card =
      ((range n).filter (fun l => P (l + 1))).card + (if P 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']

lemma sum_ite_range {N w : ℕ} (hw : w < N) (a : ℝ) :
    ∑ z ∈ range N, (if z = w then a else 1) = N - 1 + a := by
  have : ∀ z, (if z = w then a else (1 : ℝ)) = 1 + (if z = w then a - 1 else 0) := by
    intro z; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', hw]
  ring

/-- The moment generating function over `d n` consecutive digits. -/
lemma mgf_block {d w : ℕ} (hw : w < 10 ^ d) (lam : ℝ) (n : ℕ) :
    ∑ z ∈ range (10 ^ (d * n)),
        Real.exp (lam * ((range n).filter (fun l => z / 10 ^ (d * l) % 10 ^ d = w)).card) =
      (10 ^ d - 1 + Real.exp lam) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show d * (n + 1) = d + d * n by ring, sum_range_ten_pow_add]
    have hsplit : ∀ z₁ ∈ range (10 ^ d), ∀ z₂ : ℕ,
        ((range (n + 1)).filter
          (fun l => (z₁ + 10 ^ d * z₂) / 10 ^ (d * l) % 10 ^ d = w)).card =
        ((range n).filter (fun l => z₂ / 10 ^ (d * l) % 10 ^ d = w)).card +
          (if z₁ = w then 1 else 0) := by
      intro z₁ hz₁ z₂
      rw [Finset.mem_range] at hz₁
      rw [card_filter_range_succ']
      congr 1
      · congr 1
        apply Finset.filter_congr
        intro l _
        rw [show d * (l + 1) = d + d * l by ring, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hz₁, zero_add]
      · simp only [mul_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz₁]
    have hterm : ∀ z₁ ∈ range (10 ^ d), ∀ z₂ : ℕ, Real.exp (lam *
        ((range (n + 1)).filter (fun l => (z₁ + 10 ^ d * z₂) / 10 ^ (d * l) % 10 ^ d = w)).card) =
        Real.exp (lam * ((range n).filter (fun l => z₂ / 10 ^ (d * l) % 10 ^ d = w)).card) *
          (if z₁ = w then Real.exp lam else 1) := by
      intro z₁ hz₁ z₂
      rw [hsplit z₁ hz₁ z₂]
      split_ifs
      · push_cast
        rw [mul_add, mul_one, Real.exp_add]
      · simp
    rw [Finset.sum_congr rfl (fun z₁ hz₁ => Finset.sum_congr rfl (fun z₂ _ => hterm z₁ hz₁ z₂)),
      Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih, sum_ite_range hw, pow_succ]
    push_cast [Nat.one_le_pow _ _ (by norm_num : 0 < 10)]
    ring

lemma div_add_mul_div {y₁ i y' e : ℕ} (hy : y₁ < 10 ^ i) :
    (y₁ + 10 ^ i * y') / 10 ^ (i + e) = y' / 10 ^ e := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hy, zero_add]

/-- The moment generating function of one class. -/
lemma mgf_class {d w i n m : ℕ} (hw : w < 10 ^ d) (hm : i + d * n ≤ m) (lam : ℝ) :
    ∑ y ∈ range (10 ^ m), Real.exp (lam * classCount d w y i n) =
      10 ^ (m - d * n) * (10 ^ d - 1 + Real.exp lam) ^ n := by
  obtain ⟨r, hr⟩ : ∃ r, m = i + (d * n + r) := ⟨m - i - d * n, by omega⟩
  subst hr
  rw [sum_range_ten_pow_add]
  have h1 : ∀ y₁ ∈ range (10 ^ i), ∀ y' : ℕ, classCount d w (y₁ + 10 ^ i * y') i n =
      ((range n).filter (fun l => y' / 10 ^ (d * l) % 10 ^ d = w)).card := by
    intro y₁ hy₁ y'
    rw [Finset.mem_range] at hy₁
    unfold classCount
    congr 1
    apply Finset.filter_congr
    intro l _
    rw [div_add_mul_div hy₁]
  rw [Finset.sum_congr rfl (fun y₁ hy₁ => Finset.sum_congr rfl (fun y' _ => by rw [h1 y₁ hy₁ y']))]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_ten_pow_add]
  have h2 : ∀ z ∈ range (10 ^ (d * n)), ∀ y₃ : ℕ,
      ((range n).filter (fun l => (z + 10 ^ (d * n) * y₃) / 10 ^ (d * l) % 10 ^ d = w)).card =
      ((range n).filter (fun l => z / 10 ^ (d * l) % 10 ^ d = w)).card := by
    intro z hz y₃
    congr 1
    apply Finset.filter_congr
    intro l hl
    rw [Finset.mem_range] at hl
    have e : 10 ^ (d * n) * y₃ = 10 ^ (d * l) * (10 ^ d * (10 ^ (d * (n - l - 1)) * y₃)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      have : d * l + d + d * (n - l - 1) = d * (l + 1 + (n - l - 1)) := by ring
      rw [this, show l + 1 + (n - l - 1) = n by omega]
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rw [Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun y₃ _ => by rw [h2 z hz y₃]))]
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mgf_block hw,
    show i + (d * n + r) - d * n = i + r by omega, pow_add]
  push_cast
  ring

lemma exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

/-- The normalized moment generating function. -/
lemma mgf_class_le {d w i n m : ℕ} (hw : w < 10 ^ d) (hm : i + d * n ≤ m) {lam : ℝ}
    (hl : |lam| ≤ 1) :
    ∑ y ∈ range (10 ^ m), Real.exp (lam * classCount d w y i n) ≤
      10 ^ m * Real.exp (n * (lam / 10 ^ d + lam ^ 2)) := by
  rw [mgf_class hw hm]
  set p : ℝ := 1 / 10 ^ d with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h10 : (10 : ℝ) ^ d - 1 + Real.exp lam = 10 ^ d * (1 - p + p * Real.exp lam) := by
    rw [hp]; field_simp
  have hq : 1 - p + p * Real.exp lam ≤ Real.exp (lam * p + lam ^ 2) := by
    have h1 := exp_le_quad hl
    have h2 : 1 - p + p * Real.exp lam ≤ 1 + (lam * p + lam ^ 2) := by
      have : p * Real.exp lam ≤ p * (1 + lam + lam ^ 2) := mul_le_mul_of_nonneg_left h1 hp0
      have : p * lam ^ 2 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam]
      nlinarith
    exact h2.trans (by linarith [Real.add_one_le_exp (lam * p + lam ^ 2)])
  have hq0 : 0 ≤ 1 - p + p * Real.exp lam := by
    have := Real.exp_pos lam
    nlinarith
  rw [h10, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, show m - d * n + d * n = m by omega]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (1 - p + p * Real.exp lam) ^ n ≤ (Real.exp (lam * p + lam ^ 2)) ^ n :=
        pow_le_pow_left₀ hq0 hq n
    _ = Real.exp (n * (lam / 10 ^ d + lam ^ 2)) := by
        rw [← Real.exp_nat_mul, hp]; ring_nf

/-- Counting by an exponential weight. -/
lemma card_filter_le_sum_exp {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ)
    (hf : ∀ y ∈ s, P y → 0 ≤ f y) :
    ((s.filter P).card : ℝ) ≤ ∑ y ∈ s, Real.exp (f y) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  calc ∑ y ∈ s.filter P, ((1 : ℕ) : ℝ) ≤ ∑ y ∈ s.filter P, Real.exp (f y) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [Finset.mem_filter] at hy
        simp only [Nat.cast_one]
        exact Real.one_le_exp (hf y hy.1 hy.2)
    _ ≤ ∑ y ∈ s, Real.exp (f y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)

/-- **The Chernoff bound for one class.** -/
lemma class_tail {d w i n m : ℕ} (hw : w < 10 ^ d) (hm : i + d * n ≤ m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (((range (10 ^ m)).filter
        (fun y => θ * n ≤ |(classCount d w y i n : ℝ) - n / 10 ^ d|)).card : ℝ) ≤
      2 * 10 ^ m * Real.exp (-(θ ^ 2 * n / 4)) := by
  set lam := θ / 2 with hlam
  have hl : |lam| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hl' : |-lam| ≤ 1 := by rw [abs_neg]; exact hl
  set c : ℕ → ℝ := fun y => (classCount d w y i n : ℝ) with hc
  -- the upper tail
  have hup : (((range (10 ^ m)).filter (fun y => θ * n ≤ c y - n / 10 ^ d)).card : ℝ) ≤
      10 ^ m * Real.exp (-(θ ^ 2 * n / 4)) := by
    refine (card_filter_le_sum_exp _ (fun y => lam * (c y - n / 10 ^ d - θ * n))
      (fun y _ hy => mul_nonneg (by positivity) (by linarith))).trans ?_
    have e : ∀ y, Real.exp (lam * (c y - n / 10 ^ d - θ * n)) =
        Real.exp (-(lam * (n / 10 ^ d + θ * n))) * Real.exp (lam * classCount d w y i n) := by
      intro y; rw [← Real.exp_add]; congr 1; simp only [hc]; ring
    simp_rw [e, ← Finset.mul_sum]
    calc Real.exp (-(lam * (n / 10 ^ d + θ * n))) *
          ∑ y ∈ range (10 ^ m), Real.exp (lam * classCount d w y i n)
        ≤ Real.exp (-(lam * (n / 10 ^ d + θ * n))) *
            (10 ^ m * Real.exp (n * (lam / 10 ^ d + lam ^ 2))) :=
          mul_le_mul_of_nonneg_left (mgf_class_le hw hm hl) (Real.exp_pos _).le
      _ = 10 ^ m * Real.exp (-(θ ^ 2 * n / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          rw [hlam]
          ring
  -- the lower tail
  have hlo : (((range (10 ^ m)).filter (fun y => θ * n ≤ n / 10 ^ d - c y)).card : ℝ) ≤
      10 ^ m * Real.exp (-(θ ^ 2 * n / 4)) := by
    refine (card_filter_le_sum_exp _ (fun y => lam * (n / 10 ^ d - c y - θ * n))
      (fun y _ hy => mul_nonneg (by positivity) (by linarith))).trans ?_
    have e : ∀ y, Real.exp (lam * (n / 10 ^ d - c y - θ * n)) =
        Real.exp (lam * (n / 10 ^ d - θ * n)) * Real.exp (-lam * classCount d w y i n) := by
      intro y; rw [← Real.exp_add]; congr 1; simp only [hc]; ring
    simp_rw [e, ← Finset.mul_sum]
    calc Real.exp (lam * (n / 10 ^ d - θ * n)) *
          ∑ y ∈ range (10 ^ m), Real.exp (-lam * classCount d w y i n)
        ≤ Real.exp (lam * (n / 10 ^ d - θ * n)) *
            (10 ^ m * Real.exp (n * (-lam / 10 ^ d + (-lam) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mgf_class_le hw hm hl') (Real.exp_pos _).le
      _ = 10 ^ m * Real.exp (-(θ ^ 2 * n / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          rw [hlam]
          ring
  have hsub : (range (10 ^ m)).filter (fun y => θ * n ≤ |c y - n / 10 ^ d|) ⊆
      (range (10 ^ m)).filter (fun y => θ * n ≤ c y - n / 10 ^ d) ∪
        (range (10 ^ m)).filter (fun y => θ * n ≤ n / 10 ^ d - c y) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_union] at hy ⊢
    rcases le_abs'.1 hy.2 with h | h
    · right; exact ⟨hy.1, by linarith⟩
    · left; exact ⟨hy.1, h⟩
  have := Finset.card_le_card hsub
  have h2 := (Finset.card_union_le
    ((range (10 ^ m)).filter (fun y => θ * n ≤ c y - n / 10 ^ d))
    ((range (10 ^ m)).filter (fun y => θ * n ≤ n / 10 ^ d - c y)))
  have h3 : (((range (10 ^ m)).filter (fun y => θ * n ≤ |c y - n / 10 ^ d|)).card : ℝ) ≤
      ((range (10 ^ m)).filter (fun y => θ * n ≤ c y - n / 10 ^ d)).card +
        ((range (10 ^ m)).filter (fun y => θ * n ≤ n / 10 ^ d - c y)).card := by
    exact_mod_cast this.trans h2
  simp only [hc] at h3 hup hlo ⊢
  linarith

/-- The class sizes. -/
def classLen (d N i : ℕ) : ℕ := (N + d - 1 - i) / d

lemma lt_classLen_iff {d N i l : ℕ} (hd : 1 ≤ d) (hi : i < d) :
    l < classLen d N i ↔ i + d * l < N := by
  unfold classLen
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul]
  have : l * d = d * l := mul_comm _ _
  omega

/-- The occurrences split into the `d` classes. -/
lemma blockCount_eq_sum {d w y N : ℕ} (hd : 1 ≤ d) :
    blockCount d w y N = ∑ i ∈ range d, classCount d w y i (classLen d N i) := by
  classical
  unfold blockCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p % d) (t := range d)
    (fun p _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  unfold classCount
  apply Finset.card_nbij' (fun p => p / d) (fun l => i + d * l)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨(lt_classLen_iff hd hi).2 ?_, ?_⟩
    · have := Nat.mod_add_div p d
      rw [hp.2] at this
      omega
    · have := Nat.mod_add_div p d
      rw [hp.2] at this
      rw [this]
      exact hp.1.2
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hl ⊢
    refine ⟨⟨(lt_classLen_iff hd hi).1 hl.1, hl.2⟩, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp
    have := Nat.mod_add_div p d
    rw [hp.2] at this
    simp only
    omega
  · intro l _
    simp only
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

lemma sum_classLen {d N : ℕ} (hd : 1 ≤ d) : ∑ i ∈ range d, classLen d N i = N := by
  have := blockCount_eq_sum (w := 0) (y := 0) (N := N) hd
  have h1 : blockCount d 0 0 N = N := by
    unfold blockCount
    rw [Finset.filter_true_of_mem (fun p _ => by simp), Finset.card_range]
  have h2 : ∀ i ∈ range d, classCount d 0 0 i (classLen d N i) = classLen d N i := by
    intro i _
    unfold classCount
    rw [Finset.filter_true_of_mem (fun p _ => by simp), Finset.card_range]
  rw [h1, Finset.sum_congr rfl h2] at this
  exact this.symm

lemma classLen_ge {d N i : ℕ} (hi : i < d) : N / d ≤ classLen d N i := by
  unfold classLen
  exact Nat.div_le_div_right (by omega)

/-- **The Chernoff bound for a block.** -/
theorem block_tail {d N m w : ℕ} (hd : 1 ≤ d) (hw : w < 10 ^ d) (hNm : N + d - 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (((range (10 ^ m)).filter
        (fun y => θ * N < |(blockCount d w y N : ℝ) - N / 10 ^ d|)).card : ℝ) ≤
      2 * d * 10 ^ m * Real.exp (-(θ ^ 2 * (N / d : ℕ) / 4)) := by
  classical
  have hcl : ∀ i ∈ range d, i + d * classLen d N i ≤ m := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold classLen
    have := Nat.mul_div_le (N + d - 1 - i) d
    omega
  have hsub : (range (10 ^ m)).filter
      (fun y => θ * N < |(blockCount d w y N : ℝ) - N / 10 ^ d|) ⊆
      (range d).biUnion (fun i => (range (10 ^ m)).filter (fun y => θ * (classLen d N i) ≤
        |(classCount d w y i (classLen d N i) : ℝ) - (classLen d N i) / 10 ^ d|)) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hall : ∀ i ∈ range d, |(classCount d w y i (classLen d N i) : ℝ) -
        (classLen d N i) / 10 ^ d| < θ * (classLen d N i) := by
      intro i hi
      have := hcon i hi
      simp only [Finset.mem_filter, not_and, not_le] at this
      exact this hy.1
    have hsum : |(blockCount d w y N : ℝ) - N / 10 ^ d| ≤
        ∑ i ∈ range d, |(classCount d w y i (classLen d N i) : ℝ) - (classLen d N i) / 10 ^ d| := by
      rw [blockCount_eq_sum hd]
      have hN : (N : ℝ) = ∑ i ∈ range d, (classLen d N i : ℝ) := by
        exact_mod_cast (sum_classLen hd).symm
      rw [hN, Finset.sum_div]
      push_cast
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hlt : ∑ i ∈ range d, |(classCount d w y i (classLen d N i) : ℝ) -
        (classLen d N i) / 10 ^ d| ≤ ∑ i ∈ range d, θ * (classLen d N i) :=
      Finset.sum_le_sum fun i hi => (hall i hi).le
    have hθN : ∑ i ∈ range d, θ * (classLen d N i : ℝ) = θ * N := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_classLen hd
    linarith [hy.2]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard' : (((range (10 ^ m)).filter
      (fun y => θ * N < |(blockCount d w y N : ℝ) - N / 10 ^ d|)).card : ℝ) ≤
      ∑ i ∈ range d, (((range (10 ^ m)).filter (fun y => θ * (classLen d N i) ≤
        |(classCount d w y i (classLen d N i) : ℝ) - (classLen d N i) / 10 ^ d|)).card : ℝ) := by
    exact_mod_cast hcard
  refine hcard'.trans ?_
  calc ∑ i ∈ range d, (((range (10 ^ m)).filter (fun y => θ * (classLen d N i) ≤
        |(classCount d w y i (classLen d N i) : ℝ) - (classLen d N i) / 10 ^ d|)).card : ℝ)
      ≤ ∑ i ∈ range d, 2 * 10 ^ m * Real.exp (-(θ ^ 2 * (classLen d N i) / 4)) :=
        Finset.sum_le_sum fun i hi => class_tail hw (hcl i hi) hθ0 hθ1
    _ ≤ ∑ _i ∈ range d, 2 * 10 ^ m * Real.exp (-(θ ^ 2 * (N / d : ℕ) / 4)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        have : ((N / d : ℕ) : ℝ) ≤ classLen d N i := by exact_mod_cast classLen_ge hi
        have : 0 ≤ θ ^ 2 := sq_nonneg θ
        nlinarith
    _ = 2 * d * 10 ^ m * Real.exp (-(θ ^ 2 * (N / d : ℕ) / 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end ZeroFreePowers
