import ZeroFreePowers.Sec6Smooth

/-!
# Section 6: preparations for Theorem 6.5

* `digits_block_gen`: the `m` digits of `2^j y` in the positions `j - m, …, j - 1` form
  `⌊10^m (y mod 5^j) / 5^j⌋`.
* `card_digits_fixed`: among the `k`-digit words, those with prescribed digits at the places of a
  set `S ⊆ [0, k)` number `10^(k - |S|)`.
* `sum_mul_mod`: for `a` prime to `Q`, `∑_{y < Q K} g(a y mod Q) = K ∑_{x < Q} g(x)`.
* `abs_prod_sub_prod_le`: `|∏ aᵢ - ∏ bᵢ| ≤ ∑ |aᵢ - bᵢ|` for numbers in `[0, 1]`.
-/

namespace ZeroFreePowers

open Finset

/-- **Digits of `2^j y` as a residue.** -/
lemma digits_block_gen {j m : ℕ} (hm : m ≤ j) (y : ℕ) :
    2 ^ j * y / 10 ^ (j - m) % 10 ^ m = 10 ^ m * (y % 5 ^ j) / 5 ^ j := by
  set r := y % 5 ^ j with hr
  set q := y / 5 ^ j with hq
  have hr5 : r < 5 ^ j := Nat.mod_lt _ (by positivity)
  have h2n : 2 ^ j * y = 10 ^ (j - m) * (10 ^ m * q) + 2 ^ j * r := by
    have e2 : y = 5 ^ j * q + r := (Nat.div_add_mod _ _).symm
    have e3 : (10 : ℕ) ^ (j - m) * 10 ^ m = 2 ^ j * 5 ^ j := by
      rw [← pow_add, show j - m + m = j by omega, ← mul_pow]; norm_num
    rw [e2, mul_add, ← mul_assoc, ← mul_assoc, e3]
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

/-- **Words with prescribed digits.** -/
lemma card_digits_fixed : ∀ (k : ℕ) (S : Finset ℕ) (c : ℕ → ℕ), S ⊆ range k → (∀ s ∈ S, c s < 10) →
    ((range (10 ^ k)).filter (fun v => ∀ s ∈ S, digit v s = c s)).card = 10 ^ (k - S.card) := by
  intro k
  induction k with
  | zero =>
    intro S c hS _
    have : S = ∅ := Finset.subset_empty.1 (by simpa using hS)
    subst this
    simp
  | succ k ih =>
    intro S c hS hc
    classical
    set S' := (S.erase 0).image (fun s => s - 1) with hS'
    set c' : ℕ → ℕ := fun s => c (s + 1) with hc'
    have hS'sub : S' ⊆ range k := by
      intro s hs
      simp only [hS', Finset.mem_image, Finset.mem_erase] at hs
      obtain ⟨t, ⟨ht0, htS⟩, rfl⟩ := hs
      have := Finset.mem_range.1 (hS htS)
      rw [Finset.mem_range]; omega
    have hc'S : ∀ s ∈ S', c' s < 10 := by
      intro s hs
      simp only [hS', Finset.mem_image, Finset.mem_erase] at hs
      obtain ⟨t, ⟨ht0, htS⟩, rfl⟩ := hs
      simp only [hc']
      rw [show t - 1 + 1 = t by omega]
      exact hc t htS
    have hinj : Set.InjOn (fun s => s - 1) ↑(S.erase 0) := by
      intro s hs t ht h
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hs ht
      simp only at h
      omega
    have hcardS' : S'.card = (S.erase 0).card := Finset.card_image_of_injOn hinj
    have hdig : ∀ d v : ℕ, d < 10 → ((∀ s ∈ S, digit (d + 10 * v) s = c s) ↔
        ((0 ∈ S → d = c 0) ∧ ∀ s ∈ S', digit v s = c' s)) := by
      intro d v hd
      have h0 : digit (d + 10 * v) 0 = d := by
        rw [digit_zero]; omega
      have hsucc : ∀ s, digit (d + 10 * v) (s + 1) = digit v s := by
        intro s
        rw [digit_succ]
        congr 1
        omega
      constructor
      · intro h
        refine ⟨fun h0S => by rw [← h0]; exact h 0 h0S, fun s hs => ?_⟩
        simp only [hS', Finset.mem_image, Finset.mem_erase] at hs
        obtain ⟨t, ⟨ht0, htS⟩, rfl⟩ := hs
        have := h t htS
        rw [show t = t - 1 + 1 by omega, hsucc] at this
        simp only [hc']
        rw [show t - 1 + 1 = t by omega] at this ⊢
        exact this
      · rintro ⟨h0', hS'v⟩ s hs
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · rw [h0]; exact h0' hs
        · rw [show s = s - 1 + 1 by omega, hsucc]
          have := hS'v (s - 1) (Finset.mem_image.2 ⟨s, Finset.mem_erase.2 ⟨by omega, hs⟩, rfl⟩)
          simp only [hc'] at this
          rw [show s - 1 + 1 = s by omega] at this ⊢
          exact this
    -- count by the units digit
    have hcount : ((range (10 ^ (k + 1))).filter (fun v => ∀ s ∈ S, digit v s = c s)).card =
        ∑ d ∈ range 10, if (0 ∈ S → d = c 0) then
          ((range (10 ^ k)).filter (fun v => ∀ s ∈ S', digit v s = c' s)).card else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, show k + 1 = 1 + k by ring,
        sum_range_ten_pow_add, pow_one]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_range] at hd
      split_ifs with hd0
      · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        congr 1
        exact propext ((hdig d v hd).trans ⟨fun h => h.2, fun h => ⟨hd0, h⟩⟩)
      · apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        rw [hdig d v hd]
        exact fun h => hd0 h.1
    rw [hcount, ih S' c' hS'sub hc'S, hcardS']
    by_cases h0S : 0 ∈ S
    · have hc0 : c 0 < 10 := hc 0 h0S
      rw [Finset.sum_eq_single (c 0)]
      · rw [if_pos (fun _ => rfl), Finset.card_erase_of_mem h0S]
        have : 1 ≤ S.card := Finset.card_pos.2 ⟨0, h0S⟩
        have hle : S.card ≤ k + 1 := by
          have := Finset.card_le_card hS; simpa using this
        congr 1; omega
      · intro d _ hd
        rw [if_neg (fun h => hd (h h0S))]
      · intro h; exact absurd (Finset.mem_range.2 hc0) h
    · rw [Finset.erase_eq_of_notMem h0S]
      simp only [show ∀ d : ℕ, (0 ∈ S → d = c 0) ↔ True from fun d => ⟨fun _ => trivial,
        fun _ h => absurd h h0S⟩, if_true, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hle : S.card ≤ k := by
        have : S ⊆ (range (k + 1)).erase 0 := by
          intro s hs
          exact Finset.mem_erase.2 ⟨fun h => h0S (h ▸ hs), hS hs⟩
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at this
        omega
      rw [show k + 1 - S.card = (k - S.card) + 1 by omega, pow_succ]
      ring

/-- **Equidistribution of `a y mod Q`** over a range of length `Q K`, for `a` prime to `Q`. -/
lemma sum_mul_mod {M : Type*} [AddCommMonoid M] {Q a : ℕ} (hQ : 0 < Q) (ha : Nat.Coprime a Q)
    (K : ℕ) (g : ℕ → M) :
    ∑ y ∈ range (Q * K), g (a * y % Q) = K • ∑ x ∈ range Q, g x := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    have hshift : ∀ y, g (a * (Q * K + y) % Q) = g (a * y % Q) := by
      intro y
      congr 1
      rw [Nat.mul_add, ← mul_assoc, Nat.mul_comm a Q, mul_assoc, Nat.mul_add_mod]
    simp_rw [hshift]
    -- the map `y ↦ a y mod Q` permutes `range Q`
    apply Finset.sum_nbij (fun y => a * y % Q)
    · intro y _; exact Finset.mem_range.2 (Nat.mod_lt _ hQ)
    · intro y hy y' hy' h
      simp only [Finset.coe_range, Set.mem_Iio] at hy hy'
      have h1 : a * y ≡ a * y' [MOD Q] := h
      have h2 := Nat.ModEq.cancel_left_of_coprime ha.symm h1
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at h2
    · intro x hx
      rw [Finset.coe_range, Set.mem_Iio] at hx
      rcases Nat.lt_or_ge 1 Q with hQ1 | hQ1
      · obtain ⟨b, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha hQ1
        refine ⟨b * x % Q, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hQ)), ?_⟩
        simp only
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod (a * b), hb.2, one_mul,
          Nat.mod_mod, Nat.mod_eq_of_lt hx]
      · have hQ1' : Q = 1 := by omega
        subst hQ1'
        refine ⟨0, Finset.mem_coe.2 (Finset.mem_range.2 hQ), ?_⟩
        simp only
        omega
    · intro y _; rfl

/-- `|∏ aᵢ - ∏ bᵢ| ≤ ∑ |aᵢ - bᵢ|` for numbers in `[0, 1]`. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have hB1 : ∏ j ∈ s, b j ≤ 1 := Finset.prod_le_one (fun j hj => hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb1 j (Finset.mem_insert_of_mem hj))
    have hB0 : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg fun j hj => hb0 j (Finset.mem_insert_of_mem hj)
    have hai : 0 ≤ a i := ha0 i (Finset.mem_insert_self _ _)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self _ _)
    have ih' := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj)) (fun j hj => hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb1 j (Finset.mem_insert_of_mem hj))
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    calc |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j|
        ≤ |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| + |(a i - b i) * ∏ j ∈ s, b j| := abs_add_le _ _
      _ = a i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| + |a i - b i| * ∏ j ∈ s, b j := by
          rw [abs_mul, abs_mul, abs_of_nonneg hai, abs_of_nonneg hB0]
      _ ≤ 1 * ∑ j ∈ s, |a j - b j| + |a i - b i| * 1 := by
          apply add_le_add
          · exact mul_le_mul hai1 ih' (abs_nonneg _) (by norm_num)
          · exact mul_le_mul_of_nonneg_left hB1 (abs_nonneg _)
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

end ZeroFreePowers
