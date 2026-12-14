import ZeroFreePowers.PatternWords

/-!
# Fibres with prescribed zeros (Certificate 1 along a pattern)

* `split_cong`: for `u` prime to `K`, `x + M u y ≡ v (mod M K)` splits into `x ≡ v (mod M)` and
  one class of `y` modulo `K`.
* `fibP p m v`: the words of `pw p m` congruent to `v` modulo `2^m`; `fibP_le`:
  `fibP p m v ≤ (10^12)^(c+1) λ^m`, `c` the number of marked positions below `m`.
* `SwP p j`: the words of `pw p j` divisible by `2^j`, with `sum_SwP_add`.
-/

namespace ZeroFreePowers

open Finset

/-- Splitting a congruence modulo `M K`. -/
lemma split_cong {M K u : ℤ} (hM : M ≠ 0) (hu : IsCoprime u K) (x v : ℤ) :
    ∃ V : ℤ, ∀ y : ℤ, (x + M * u * y ≡ v [ZMOD M * K]) ↔ (x ≡ v [ZMOD M] ∧ y ≡ V [ZMOD K]) := by
  obtain ⟨a, b, hab⟩ := hu
  by_cases hx : x ≡ v [ZMOD M]
  · obtain ⟨e, he⟩ := Int.modEq_iff_dvd.1 hx
    refine ⟨a * e, fun y => ⟨fun h => ⟨hx, ?_⟩, fun h => ?_⟩⟩
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 h
      have h1 : e - u * y = K * q := by
        apply mul_left_cancel₀ hM
        linear_combination hq - he
      exact Int.modEq_iff_dvd.2 ⟨a * q - b * y, by linear_combination a * h1 + y * hab⟩
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 h.2
      exact Int.modEq_iff_dvd.2 ⟨u * q + b * e, by
        linear_combination he + M * u * hq - M * e * hab⟩
  · refine ⟨0, fun y => ⟨fun h => absurd ?_ hx, fun h => absurd h.1 hx⟩⟩
    have h1 := Int.ModEq.of_mul_right K h
    have h2 : x + M * u * y ≡ x [ZMOD M] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(u * y), by ring⟩
    exact h2.symm.trans h1

lemma ten_pow_eq (w : ℕ) : (10 : ℤ) ^ w = 2 ^ w * 5 ^ w := by rw [← mul_pow]; norm_num

lemma isCoprime_five_two (w m : ℕ) : IsCoprime ((5 : ℤ) ^ w) (2 ^ m) :=
  IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)

lemma isCoprime_two_five (w m : ℕ) : IsCoprime ((2 : ℤ) ^ w) (5 ^ m) :=
  IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)

/-- The 2-adic condition on `a₁ + 10^w a₂`. -/
lemma two_split (w m : ℕ) (a₁ : ℕ) (v : ℤ) :
    ∃ V : ℤ, ∀ a₂ : ℕ, (((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (w + m)]) ↔
      ((a₁ : ℤ) ≡ v [ZMOD 2 ^ w] ∧ (a₂ : ℤ) ≡ V [ZMOD 2 ^ m]) := by
  obtain ⟨V, hV⟩ := split_cong (M := 2 ^ w) (K := 2 ^ m) (by positivity) (isCoprime_five_two w m)
    a₁ v
  refine ⟨V, fun a₂ => ?_⟩
  rw [← hV, pow_add]
  push_cast
  rw [ten_pow_eq]

/-- The 5-adic condition on `z₁ + 10^w z₂ ≡ α - β (a₁ + 10^w a₂)`. -/
lemma five_split (w m : ℕ) (α β : ℤ) (a₁ z₁ : ℕ) :
    ∃ A : ℤ, ∀ a₂ z₂ : ℕ,
      (((z₁ + 10 ^ w * z₂ : ℕ) : ℤ) ≡ α - β * ((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) [ZMOD 5 ^ (w + m)]) ↔
        ((z₁ : ℤ) ≡ α - β * a₁ [ZMOD 5 ^ w] ∧ (z₂ : ℤ) ≡ A - β * a₂ [ZMOD 5 ^ m]) := by
  obtain ⟨V, hV⟩ := split_cong (M := 5 ^ w) (K := 5 ^ m) (by positivity) (isCoprime_two_five w m)
    (z₁ + β * a₁) α
  refine ⟨V, fun a₂ z₂ => ?_⟩
  have e1 : (((z₁ + 10 ^ w * z₂ : ℕ) : ℤ) ≡ α - β * ((a₁ + 10 ^ w * a₂ : ℕ) : ℤ)
      [ZMOD 5 ^ (w + m)]) ↔
      ((z₁ : ℤ) + β * a₁ + 5 ^ w * 2 ^ w * ((z₂ : ℤ) + β * a₂) ≡ α [ZMOD 5 ^ w * 5 ^ m]) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, pow_add]
    push_cast
    rw [ten_pow_eq]
    constructor <;> intro h <;> convert h using 1 <;> ring
  rw [e1, hV]
  apply and_congr
  · rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor <;> intro h <;> convert h using 1 <;> ring
  · rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor <;> intro h <;> convert h using 1 <;> ring

/-! ### Fibres -/

/-- `f_m(v)` with prescribed zeros. -/
def fibP (p : ℕ → Bool) (m : ℕ) (v : ℤ) : ℕ :=
  ((pw p m).filter (fun a : ℕ => (a : ℤ) ≡ v [ZMOD 2 ^ m])).card

lemma fibP_eq_fib {p : ℕ → Bool} {m : ℕ} (h : ∀ i < m, p i = false) (v : ℤ) :
    fibP p m v = fib m v := by
  unfold fibP fib
  rw [pw_eq_zfw h]
  unfold zfw
  rw [Finset.filter_filter]

lemma fibP_le_ten (p : ℕ → Bool) (v : ℤ) : fibP p 1 v ≤ 10 := by
  unfold fibP
  refine (Finset.card_filter_le _ _).trans ?_
  unfold pw
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Concatenation: `fibP p (w + m) v ≤ fibP p w v · max_u fibP (psh p w) m u`. -/
lemma fibP_add_le (p : ℕ → Bool) (w m : ℕ) (v : ℤ) {F : ℝ}
    (hF : ∀ u : ℤ, (fibP (psh p w) m u : ℝ) ≤ F) :
    (fibP p (w + m) v : ℝ) ≤ fibP p w v * F := by
  classical
  unfold fibP
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, sum_pw_add, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a₁ _
  obtain ⟨V, hV⟩ := two_split w m a₁ v
  by_cases h1 : (a₁ : ℤ) ≡ v [ZMOD 2 ^ w]
  · rw [if_pos h1, Nat.cast_one, one_mul]
    have : ∑ a₂ ∈ pw (psh p w) m, (if ((a₁ + 10 ^ w * a₂ : ℕ) : ℤ) ≡ v [ZMOD 2 ^ (w + m)] then 1
        else 0) = ((pw (psh p w) m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ V [ZMOD 2 ^ m])).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a₂ _
      exact if_congr (by rw [hV]; exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩) rfl rfl
    rw [this]
    exact hF V
  · rw [if_neg h1, Nat.cast_zero, zero_mul]
    apply le_of_eq
    rw [Nat.cast_eq_zero]
    apply Finset.sum_eq_zero
    intro a₂ _
    rw [if_neg]
    rw [hV]
    exact fun h => h1 h.1

/-- **Certificate 1 with prescribed zeros.** -/
theorem fibP_le (m : ℕ) (p : ℕ → Bool) (v : ℤ) :
    (fibP p m v : ℝ) ≤ (10 ^ 12) ^ (cnt p m + 1) * lam ^ m := by
  have := pattern_induction (α := Bool) id
    (fun p m B => 0 ≤ B ∧ ∀ u : ℤ, (fibP p m u : ℝ) ≤ B)
    (C₀ := 10 ^ 11) (C₁ := 10) (μ := lam) (by norm_num) (by norm_num) one_le_lam
    (fun p m B B' h hB => ⟨h.1.trans hB, fun u => (h.2 u).trans hB⟩)
    (fun p m h => ⟨by have := lam_pos; positivity, fun u => by
      rw [fibP_eq_fib (by simpa using h)]; exact fib_le m u⟩)
    (fun p => ⟨by norm_num, fun u => by exact_mod_cast fibP_le_ten p u⟩)
    (fun p w m B₁ B₂ h₁ h₂ hB₁ hB₂ => ⟨mul_nonneg h₁ h₂, fun u =>
      (fibP_add_le p w m u hB₂.2).trans (mul_le_mul_of_nonneg_right (hB₁.2 u) h₂)⟩) m p
  have e : (10 : ℝ) ^ 11 * 10 = 10 ^ 12 := by norm_num
  rw [e] at this
  exact this.2 v

/-! ### Words divisible by `2^j` -/

/-- `𝒮_j` with prescribed zeros. -/
def SwP (p : ℕ → Bool) (j : ℕ) : Finset ℕ := (pw p j).filter (fun a => 2 ^ j ∣ a)

lemma mem_SwP {p : ℕ → Bool} {j a : ℕ} : a ∈ SwP p j ↔ a ∈ pw p j ∧ 2 ^ j ∣ a := by
  unfold SwP
  rw [Finset.mem_filter]

lemma card_SwP (p : ℕ → Bool) (j : ℕ) : (SwP p j).card = fibP p j 0 := by
  unfold SwP fibP
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Int.modEq_zero_iff_dvd, show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by push_cast; rfl,
    Int.natCast_dvd_natCast]

/-- A word of positive length with a nonzero units digit, divisible by its power of two, is
prime to 5. -/
lemma not_five_dvd_of_mem_SwP {p : ℕ → Bool} (hp : p 0 = false) {s a : ℕ} (hs : 1 ≤ s)
    (ha : a ∈ SwP p s) : ¬ 5 ∣ a := by
  rw [mem_SwP, mem_pw] at ha
  obtain ⟨⟨_, hd⟩, h2⟩ := ha
  have h0 : digit a 0 ≠ 0 := by
    intro h
    have := (hd 0 (by omega)).1 h
    rw [hp] at this
    exact absurd this (by simp)
  rw [digit_zero] at h0
  have he : 2 ∣ a := (dvd_pow_self 2 (by omega)).trans h2
  omega

/-- Sums over `𝒮_(w+m)` with prescribed zeros, by the low block and the high block. -/
lemma sum_SwP_add {M : Type*} [AddCommMonoid M] (p : ℕ → Bool) (w m : ℕ) (f : ℕ → M) :
    ∑ a ∈ SwP p (w + m), f a = ∑ a₁ ∈ SwP p w, ∑ a₂ ∈ (pw (psh p w) m).filter
      (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]), f (a₁ + 10 ^ w * a₂) := by
  classical
  unfold SwP
  rw [Finset.sum_filter, sum_pw_add, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a₁ _
  rw [Finset.sum_filter]
  by_cases h2 : 2 ^ w ∣ a₁
  · rw [if_pos h2]
    apply Finset.sum_congr rfl
    intro a₂ _
    exact if_congr (kappa_spec h2 a₂) rfl rfl
  · rw [if_neg h2]
    apply Finset.sum_eq_zero
    intro a₂ _
    rw [if_neg]
    intro h
    apply h2
    have hw : 2 ^ w ∣ a₁ + 10 ^ w * a₂ := (pow_dvd_pow 2 (by omega)).trans h
    have hw' : 2 ^ w ∣ 10 ^ w * a₂ :=
      Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (by norm_num) w) a₂
    exact (Nat.dvd_add_right hw').1 (by rwa [Nat.add_comm] at hw)

lemma card_highP_le {p : ℕ → Bool} {w m a₁ F : ℕ} (hF : ∀ v : ℤ, fibP (psh p w) m v ≤ F) :
    ((pw (psh p w) m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m])).card ≤ F :=
  hF (kappa w m a₁)

end ZeroFreePowers
