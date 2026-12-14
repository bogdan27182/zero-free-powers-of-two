import ZeroFreePowers.Sec6JointA

/-!
# Theorem 6.5, parts B and C: smoothing errors and the uniform model

* `prod_sub_Fsm_le`: `|∏ᵢ fᵢ(y) - Fsm(y)| ≤ ∑ᵢ ([xᵢ(y) unsafe] + 8 Qᵢ/(H D))`, where
  `fᵢ(y) = [xᵢ(y) ∈ Iᵢ]` is the exact digit indicator.
* `card_unsafe_le`: `#{x < Q : x unsafe} ≤ 6D`; `card_unsafe_unif`: over all residues modulo
  `5^(2J)`, `xᵢ(y)` is unsafe for at most `5^(2J) · 6D/Qᵢ` of them.
* `card_digits_unif`: over all residues `y` modulo `5^(2J)`, the number of `y` for which
  `2^(2J) y` has the digits `cᵢ` at the distinct positions `pᵢ ∈ [J, 2J)` is
  `10^(J-r) (5^(2J)/10^J ± 1)`.
-/

namespace ZeroFreePowers

open Finset

/-- The exact digit indicator in terms of `xᵢ`. -/
lemma digit_iff_mem {J p c y : ℕ} (hp : p < 2 * J) :
    digit (2 ^ (2 * J) * y) p = c ↔ xI J p y ∈ Ico (lo (p + 1) 1 c) (lo (p + 1) 1 (c + 1)) := by
  rw [digit_eq_xI hp, ← div_eq_iff_mem, pow_one]

/-- The product of the exact indicators against the smoothed product. -/
lemma prod_sub_Fsm_le {r J H : ℕ} (p c : Fin r → ℕ) (hc : ∀ i, c i < 10)
    (hH : 1 ≤ H) (hHQ : ∀ i, H ≤ 5 ^ (p i + 1)) (D : Fin r → ℕ) (hD : ∀ i, 1 ≤ D i) (y : ℕ) :
    |(∏ i, (if xI J (p i) y ∈ Ico (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) then (1 : ℝ)
        else 0)) - Fsm J H p c y| ≤
      ∑ i, ((if Safe (5 ^ (p i + 1)) (D i) (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
          (xI J (p i) y) then (0 : ℝ) else 1) + 8 * ((5 ^ (p i + 1) : ℕ) : ℝ) / ((H : ℝ) * D i)) := by
  unfold Fsm
  have hb : ∀ i, lo (p i + 1) 1 (c i + 1) ≤ 5 ^ (p i + 1) := by
    intro i
    have := lo_mono (j := p i + 1) (m := 1) (show c i + 1 ≤ 10 ^ 1 by have := hc i; omega)
    rwa [lo_top] at this
  refine (abs_prod_sub_prod_le univ _ _ (fun i _ => by split_ifs <;> norm_num)
    (fun i _ => by split_ifs <;> norm_num) (fun i _ => smooth_nonneg _ _ _ _ _)
    (fun i _ => smooth_le_one hH (hHQ i) (hb i) _)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hxQ : xI J (p i) y < 5 ^ (p i + 1) := Nat.mod_lt _ (by positivity)
  by_cases hs : Safe (5 ^ (p i + 1)) (D i) (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
      (xI J (p i) y)
  · rw [if_pos hs, zero_add]
    exact smooth_err hH (hHQ i) (hb i) (hD i) hxQ hs
  · rw [if_neg hs]
    have h0 := smooth_nonneg (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
      (xI J (p i) y)
    have h1 := smooth_le_one (a := lo (p i + 1) 1 (c i)) hH (hHQ i) (hb i) (xI J (p i) y)
    have h2 : |(if xI J (p i) y ∈ Ico (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1)) then (1 : ℝ)
        else 0) - smooth (5 ^ (p i + 1)) H (lo (p i + 1) 1 (c i)) (lo (p i + 1) 1 (c i + 1))
          (xI J (p i) y)| ≤ 1 := by
      rw [abs_le]
      constructor <;> split_ifs <;> linarith
    have : (0 : ℝ) ≤ 8 * ((5 ^ (p i + 1) : ℕ) : ℝ) / ((H : ℝ) * D i) := by positivity
    linarith

/-- The unsafe residues are few. -/
lemma card_unsafe_le {Q D a b : ℕ} (hab : a ≤ b) (hb : b ≤ Q) :
    ((range Q).filter (fun x => ¬ Safe Q D a b x)).card ≤ 6 * D := by
  classical
  have hsub : (range Q).filter (fun x => ¬ Safe Q D a b x) ⊆
      Ico 0 (min D Q) ∪ Ico (Q - D) Q ∪ Ico (a - D) (min (a + D) Q) ∪ Ico (b - D) (min (b + D) Q) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have := not_safe_mem hx.1 hab hb hx.2
    simp only [Finset.mem_union]
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le (Ico 0 (min D Q) ∪ Ico (Q - D) Q) (Ico (a - D) (min (a + D) Q))
  have h2 := Finset.card_union_le (Ico 0 (min D Q)) (Ico (Q - D) Q)
  simp only [Nat.card_Ico] at h1 h2 ⊢
  omega

/-- Over all residues modulo `5^(2J)`, `xᵢ(y)` is rarely unsafe. -/
lemma card_unsafe_unif {J p D a b : ℕ} (hp : p < 2 * J) (hab : a ≤ b) (hb : b ≤ 5 ^ (p + 1)) :
    ((range (5 ^ (2 * J))).filter (fun y => ¬ Safe (5 ^ (p + 1)) D a b (xI J p y))).card ≤
      5 ^ (2 * J - p - 1) * (6 * D) := by
  classical
  have hQ : 0 < 5 ^ (p + 1) := by positivity
  have hcop : Nat.Coprime (2 ^ (2 * J - p - 1)) (5 ^ (p + 1)) := Nat.Coprime.pow _ _ (by norm_num)
  have h5 : 5 ^ (2 * J) = 5 ^ (p + 1) * 5 ^ (2 * J - p - 1) := by rw [← pow_add]; congr 1; omega
  have hsum := sum_mul_mod (M := ℕ) hQ hcop (5 ^ (2 * J - p - 1))
    (fun x => if Safe (5 ^ (p + 1)) D a b x then 0 else 1)
  rw [← h5] at hsum
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have e : ∑ y ∈ range (5 ^ (2 * J)), (if ¬ Safe (5 ^ (p + 1)) D a b (xI J p y) then 1 else 0) =
      ∑ y ∈ range (5 ^ (2 * J)), (if Safe (5 ^ (p + 1)) D a b (2 ^ (2 * J - p - 1) * y % 5 ^ (p + 1))
        then 0 else 1) := by
    apply Finset.sum_congr rfl
    intro y _
    unfold xI
    split_ifs <;> simp_all
  rw [e, hsum, smul_eq_mul]
  apply Nat.mul_le_mul_left
  have := card_unsafe_le (Q := 5 ^ (p + 1)) (D := D) hab hb
  rw [Finset.card_eq_sum_ones, Finset.sum_filter] at this
  calc ∑ x ∈ range (5 ^ (p + 1)), (if Safe (5 ^ (p + 1)) D a b x then 0 else 1)
      = ∑ x ∈ range (5 ^ (p + 1)), (if ¬ Safe (5 ^ (p + 1)) D a b x then 1 else 0) := by
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp_all
    _ ≤ 6 * D := this

/-- The digits of `2^(2J) y` in the window, through `V(y) = ⌊10^J y / 5^(2J)⌋`. -/
lemma digit_window {J p y : ℕ} (hJp : J ≤ p) (hp : p < 2 * J) (hy : y < 5 ^ (2 * J)) :
    digit (2 ^ (2 * J) * y) p = digit (10 ^ J * y / 5 ^ (2 * J)) (p - J) := by
  have h := digits_block_gen (j := 2 * J) (m := J) (by omega) y
  rw [show 2 * J - J = J by omega, Nat.mod_eq_of_lt hy] at h
  rw [← h]
  unfold digit
  have hw := window_digit (y := 2 ^ (2 * J) * y / 10 ^ J) (m := J) (p := p - J) (d := 1) (by omega)
  simp only [pow_one] at hw
  rw [hw, Nat.div_div_eq_div_mul, ← pow_add, show J + (p - J) = p by omega]

lemma lo_len_ge {j m w : ℕ} :
    (5 : ℝ) ^ j / 10 ^ m - 1 ≤ ((lo j m (w + 1) - lo j m w : ℕ) : ℝ) := by
  have h1 : ((w + 1) * 5 ^ j : ℝ) ≤ 10 ^ m * lo j m (w + 1) := by
    have := (le_lo_iff (j := j) (m := m) (w := w + 1) (r := lo j m (w + 1))).1 le_rfl
    exact_mod_cast this
  have h2 : (lo j m w : ℝ) * 10 ^ m ≤ w * 5 ^ j + 10 ^ m := by
    unfold lo
    have := Nat.div_mul_le_self (w * 5 ^ j + 10 ^ m - 1) (10 ^ m)
    have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h' : ((w * 5 ^ j + 10 ^ m - 1) / 10 ^ m * 10 ^ m : ℕ) ≤ w * 5 ^ j + 10 ^ m := by omega
    exact_mod_cast h'
  have hmono := lo_mono (j := j) (m := m) (show w ≤ w + 1 by omega)
  rw [Nat.cast_sub hmono]
  have h10 : (0 : ℝ) < 10 ^ m := by positivity
  rw [div_sub_one h10.ne', div_le_iff₀ h10]
  nlinarith

/-- **The uniform model.** -/
lemma card_digits_unif {r J : ℕ} (p c : Fin r → ℕ) (hpinj : Function.Injective p)
    (hp : ∀ i, J ≤ p i ∧ p i < 2 * J) (hc : ∀ i, c i < 10) :
    |(((range (5 ^ (2 * J))).filter (fun y => ∀ i, digit (2 ^ (2 * J) * y) (p i) = c i)).card : ℝ) -
        10 ^ (J - r) * ((5 : ℝ) ^ (2 * J) / 10 ^ J)| ≤ 10 ^ (J - r) := by
  classical
  set S := (univ : Finset (Fin r)).image (fun i => p i - J) with hS
  have hinj : Set.InjOn (fun i => p i - J) ↑(univ : Finset (Fin r)) := by
    intro i _ i' _ h
    simp only at h
    have := hp i; have := hp i'
    exact hpinj (by omega)
  have hcardS : S.card = r := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  set cS : ℕ → ℕ := fun s => if h : ∃ i, p i - J = s then c h.choose else 0 with hcS
  have hcSval : ∀ i, cS (p i - J) = c i := by
    intro i
    simp only [hcS]
    have hex : ∃ i', p i' - J = p i - J := ⟨i, rfl⟩
    rw [dif_pos hex]
    congr 1
    have := hex.choose_spec
    have := hp hex.choose; have := hp i
    exact hpinj (by omega)
  have hSsub : S ⊆ range J := by
    intro s hs
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨i, rfl⟩ := hs
    have := hp i
    rw [Finset.mem_range]; omega
  have hcS10 : ∀ s ∈ S, cS s < 10 := by
    intro s hs
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨i, rfl⟩ := hs
    rw [hcSval]; exact hc i
  have hcount := card_digits_fixed J S cS hSsub hcS10
  rw [hcardS] at hcount
  set W := (range (10 ^ J)).filter (fun v => ∀ s ∈ S, digit v s = cS s) with hW
  -- the count over `y` by the value of `V(y)`
  have hV : ∀ y ∈ range (5 ^ (2 * J)), 10 ^ J * y / 5 ^ (2 * J) < 10 ^ J := by
    intro y hy
    rw [Finset.mem_range] at hy
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul_of_pos_left hy (by positivity)
  have hiff : ∀ y ∈ range (5 ^ (2 * J)), (∀ i, digit (2 ^ (2 * J) * y) (p i) = c i) ↔
      10 ^ J * y / 5 ^ (2 * J) ∈ W := by
    intro y hy
    rw [Finset.mem_range] at hy
    rw [hW, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨hV y (Finset.mem_range.2 hy), fun s hs => ?_⟩
      simp only [hS, Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨i, rfl⟩ := hs
      rw [hcSval, ← digit_window (hp i).1 (hp i).2 hy]
      exact h i
    · rintro ⟨_, h⟩ i
      rw [digit_window (hp i).1 (hp i).2 hy, ← hcSval]
      exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hcard : ((range (5 ^ (2 * J))).filter (fun y => ∀ i, digit (2 ^ (2 * J) * y) (p i) = c i)).card =
      ∑ v ∈ W, (lo (2 * J) J (v + 1) - lo (2 * J) J v) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => 10 ^ J * y / 5 ^ (2 * J)) (t := W)
      (fun y hy => (hiff y (Finset.mem_filter.1 hy).1).1 (Finset.mem_filter.1 hy).2)]
    apply Finset.sum_congr rfl
    intro v hv
    have hvlt : v < 10 ^ J := Finset.mem_range.1 (Finset.mem_filter.1 hv).1
    have hset : ((range (5 ^ (2 * J))).filter (fun y => ∀ i, digit (2 ^ (2 * J) * y) (p i) = c i)).filter
        (fun y => 10 ^ J * y / 5 ^ (2 * J) = v) = Ico (lo (2 * J) J v) (lo (2 * J) J (v + 1)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hy, _⟩, hyv⟩
        exact (div_eq_iff_mem).1 hyv
      · intro hy
        have hyv := (div_eq_iff_mem).2 hy
        have hy5 : y < 5 ^ (2 * J) := by
          have h1 := (Finset.mem_Ico.1 hy).2
          have h2 : lo (2 * J) J (v + 1) ≤ 5 ^ (2 * J) := lo_top ▸ lo_mono (by omega)
          omega
        refine ⟨⟨hy5, (hiff y (Finset.mem_range.2 hy5)).2 (hyv ▸ hv)⟩, hyv⟩
    rw [hset, Nat.card_Ico]
  rw [hcard]
  push_cast [Nat.cast_sum]
  have hlen : ∀ v ∈ W, |((lo (2 * J) J (v + 1) - lo (2 * J) J v : ℕ) : ℝ) -
      (5 : ℝ) ^ (2 * J) / 10 ^ J| ≤ 1 := by
    intro v _
    rw [abs_le]
    exact ⟨by linarith [lo_len_ge (j := 2 * J) (m := J) (w := v)],
      by linarith [lo_len_le (j := 2 * J) (m := J) (w := v)]⟩
  have hWr : (W.card : ℝ) = 10 ^ (J - r) := by rw [hcount]; push_cast; ring
  calc |∑ v ∈ W, ((lo (2 * J) J (v + 1) - lo (2 * J) J v : ℕ) : ℝ) -
        10 ^ (J - r) * ((5 : ℝ) ^ (2 * J) / 10 ^ J)|
      = |∑ v ∈ W, (((lo (2 * J) J (v + 1) - lo (2 * J) J v : ℕ) : ℝ) - (5 : ℝ) ^ (2 * J) / 10 ^ J)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hWr]
    _ ≤ ∑ v ∈ W, |((lo (2 * J) J (v + 1) - lo (2 * J) J v : ℕ) : ℝ) - (5 : ℝ) ^ (2 * J) / 10 ^ J| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ W, (1 : ℝ) := Finset.sum_le_sum hlen
    _ = 10 ^ (J - r) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hWr]

end ZeroFreePowers
