import ZeroFreePowers.Sec6Chernoff

/-!
# Section 6: blocks of digits of `2^n` as residue intervals

* `digits_block`: for `n ≥ j ≥ m`, the `m` digits of `2^n` in the positions `j - m, …, j - 1`
  (from zero at the units) form `⌊10^m r / 5^j⌋` with `r = 2^(n-j) mod 5^j`.
* `div_eq_iff_mem`: `⌊10^m r / 5^j⌋ = w` exactly when `r` lies in the interval
  `[lo w, lo (w+1))`, `lo w = ⌈w 5^j / 10^m⌉`.
* `block_dist`: along a progression of exponents, the number of terms whose block lies in a set
  `W` of words is at most `|W| (M (10^-m + 5^-j) + D)`, where `D` is the discrepancy bound of
  `interval_count_le`.
-/

namespace ZeroFreePowers

open Finset

/-- **Digits as a residue.** -/
lemma digits_block {n j m : ℕ} (hjn : j ≤ n) (hm : m ≤ j) :
    2 ^ n / 10 ^ (j - m) % 10 ^ m = 10 ^ m * (2 ^ (n - j) % 5 ^ j) / 5 ^ j := by
  set r := 2 ^ (n - j) % 5 ^ j with hr
  set q := 2 ^ (n - j) / 5 ^ j with hq
  have hr5 : r < 5 ^ j := Nat.mod_lt _ (by positivity)
  have h2n : 2 ^ n = 10 ^ (j - m) * (10 ^ m * q) + 2 ^ j * r := by
    have e1 : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (n - j) = 5 ^ j * q + r := (Nat.div_add_mod _ _).symm
    have e3 : (10 : ℕ) ^ (j - m) * 10 ^ m = 2 ^ j * 5 ^ j := by
      rw [← pow_add, show j - m + m = j by omega, ← mul_pow]; norm_num
    rw [e1, e2, ← mul_assoc, e3]
    ring
  have hsmall : 2 ^ j * r / 10 ^ (j - m) = 10 ^ m * r / 5 ^ j := by
    have e1 : 2 ^ j * r = 2 ^ (j - m) * (2 ^ m * r) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have e2 : (10 : ℕ) ^ (j - m) = 2 ^ (j - m) * 5 ^ (j - m) := by rw [← mul_pow]; norm_num
    have e3 : 10 ^ m * r = 5 ^ m * (2 ^ m * r) := by
      rw [show (10 : ℕ) = 5 * 2 by norm_num, mul_pow, mul_assoc]
    have e4 : (5 : ℕ) ^ j = 5 ^ m * 5 ^ (j - m) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2, Nat.mul_div_mul_left _ _ (by positivity), e3, e4,
      Nat.mul_div_mul_left _ _ (by positivity)]
  have hlt : 10 ^ m * r / 5 ^ j < 10 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul_of_pos_left hr5 (by positivity)
  rw [h2n, Nat.mul_add_div (by positivity), hsmall, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The lower end `⌈w 5^j / 10^m⌉` of the interval of a word. -/
def lo (j m w : ℕ) : ℕ := (w * 5 ^ j + 10 ^ m - 1) / 10 ^ m

lemma le_lo_iff {j m w r : ℕ} : lo j m w ≤ r ↔ w * 5 ^ j ≤ 10 ^ m * r := by
  unfold lo
  have h10 : 0 < 10 ^ m := by positivity
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h10]
  have : (r + 1) * 10 ^ m = 10 ^ m * r + 10 ^ m := by ring
  rw [Nat.succ_eq_add_one, this]
  omega

lemma div_eq_iff_mem {j m w r : ℕ} :
    10 ^ m * r / 5 ^ j = w ↔ r ∈ Ico (lo j m w) (lo j m (w + 1)) := by
  have h5 : 0 < 5 ^ j := by positivity
  have hlt : r < lo j m (w + 1) ↔ 10 ^ m * r < (w + 1) * 5 ^ j := by
    rw [← not_le, le_lo_iff, not_le]
  rw [show (10 ^ m * r / 5 ^ j = w ↔ w ≤ 10 ^ m * r / 5 ^ j ∧ 10 ^ m * r / 5 ^ j < w + 1) by omega,
    Nat.le_div_iff_mul_le h5, Nat.div_lt_iff_lt_mul h5, Finset.mem_Ico, le_lo_iff, hlt]

lemma lo_mono {j m w w' : ℕ} (h : w ≤ w') : lo j m w ≤ lo j m w' := by
  unfold lo
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_right (5 ^ j) h
  omega

lemma lo_top {j m : ℕ} : lo j m (10 ^ m) = 5 ^ j := by
  unfold lo
  have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [show 10 ^ m * 5 ^ j + 10 ^ m - 1 = 10 ^ m * 5 ^ j + (10 ^ m - 1) by omega,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]

lemma lo_len_le {j m w : ℕ} :
    ((lo j m (w + 1) - lo j m w : ℕ) : ℝ) ≤ 5 ^ j / 10 ^ m + 1 := by
  have h1 : (lo j m (w + 1) : ℝ) * 10 ^ m ≤ (w + 1) * 5 ^ j + 10 ^ m := by
    unfold lo
    have := Nat.div_mul_le_self ((w + 1) * 5 ^ j + 10 ^ m - 1) (10 ^ m)
    have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h' : (((w + 1) * 5 ^ j + 10 ^ m - 1) / 10 ^ m * 10 ^ m : ℕ) ≤ (w + 1) * 5 ^ j + 10 ^ m := by
      omega
    exact_mod_cast h'
  have h2 : (w : ℝ) * 5 ^ j ≤ 10 ^ m * lo j m w := by
    have := (le_lo_iff (j := j) (m := m) (w := w) (r := lo j m w)).1 le_rfl
    exact_mod_cast this
  have hmono := lo_mono (j := j) (m := m) (show w ≤ w + 1 by omega)
  rw [Nat.cast_sub hmono]
  have h10 : (0 : ℝ) < 10 ^ m := by positivity
  rw [div_add_one h10.ne', le_div_iff₀ h10]
  nlinarith

/-- **The distribution of one block along a progression.** -/
theorem block_dist {n₀ P M j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j) (hn₀ : j ≤ n₀) (B : ℕ → ℝ)
    (hB : ∀ v < j, ∀ t', ¬ 5 ∣ t' →
      ‖∑ h ∈ range M, ex ((5 ^ v * t' * 2 ^ (n₀ - j + P * h) : ℕ) / 5 ^ j)‖ ≤ B v)
    (W : Finset ℕ) (hW : W ⊆ range (10 ^ m)) :
    (((range M).filter (fun h => 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m ∈ W)).card : ℝ) ≤
      W.card * (M * (1 / 10 ^ m + 1 / 5 ^ j) + (1 + 2 * j) * ∑ v ∈ range j, B v / 5 ^ v) := by
  classical
  set D := (1 + 2 * (j : ℝ)) * ∑ v ∈ range j, B v / 5 ^ v with hD
  set x : ℕ → ℕ := fun h => 2 ^ (n₀ - j + P * h) with hx
  have hblk : ∀ h, 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m = 10 ^ m * (x h % 5 ^ j) / 5 ^ j := by
    intro h
    rw [digits_block (by omega) hm]
    simp only [hx]
    rw [show n₀ + P * h - j = n₀ - j + P * h by omega]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (range M).filter (fun h => 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m ∈ W))
    (f := fun h => 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m)
    (t := W) (fun h hh => (Finset.mem_filter.1 hh).2)]
  push_cast
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro w hw
  have hw' : w < 10 ^ m := Finset.mem_range.1 (hW hw)
  have hfib : ((range M).filter (fun h => 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m ∈ W)).filter
      (fun h => 2 ^ (n₀ + P * h) / 10 ^ (j - m) % 10 ^ m = w) =
      (range M).filter (fun h => x h % 5 ^ j ∈ Ico (lo j m w) (lo j m (w + 1))) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [hblk, div_eq_iff_mem]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [(div_eq_iff_mem).2 h3]
      exact hw
  rw [hfib]
  have hlen : lo j m w + (lo j m (w + 1) - lo j m w) ≤ 5 ^ j := by
    have h1 := lo_mono (j := j) (m := m) (show w ≤ w + 1 by omega)
    have h2 : lo j m (w + 1) ≤ 5 ^ j := lo_top ▸ lo_mono (by omega)
    omega
  have hic := interval_count_le hj hlen x B hB
  rw [Nat.add_sub_cancel' (lo_mono (show w ≤ w + 1 by omega))] at hic
  have hc := (abs_le.1 hic).2
  have hℓ := lo_len_le (j := j) (m := m) (w := w)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h5 : (0 : ℝ) < 5 ^ j := by positivity
  have hmain : (M : ℝ) * ((lo j m (w + 1) - lo j m w : ℕ) : ℝ) / 5 ^ j ≤
      M * (1 / 10 ^ m + 1 / 5 ^ j) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hM0
    rw [div_le_iff₀ h5]
    calc ((lo j m (w + 1) - lo j m w : ℕ) : ℝ) ≤ 5 ^ j / 10 ^ m + 1 := hℓ
      _ = (1 / 10 ^ m + 1 / 5 ^ j) * 5 ^ j := by field_simp
  simp only [hD] at hc ⊢
  linarith

end ZeroFreePowers
