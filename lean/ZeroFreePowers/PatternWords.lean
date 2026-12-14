import ZeroFreePowers.Affine

/-!
# Words with prescribed zeros (Proposition 2.10, first part)

A *pattern* is a function `p : ℕ → Bool`; the words `pw p m` are the `m`-digit words whose
digit at position `i < m` is zero exactly when `p i` holds. With `p` false on `[0, m)` these are
the zero-free words (`pw_eq_zfw`).

* `psh p w`: the shifted pattern `i ↦ p (w + i)`; `cntB bad p m`: the number of `i < m` with
  `bad (p i)`, additive under concatenation (`cntB_add`).
* `pattern_induction`: a bound `C₀ μ^m` on blocks free of marked positions, a bound `C₁` at one
  position, and submultiplicativity under concatenation give `(C₀ C₁)^(c+1) μ^m`, where `c` counts
  the marked positions.
* `sum_pw_add`: sums over `pw p (w + m)` split into a low and a high block.
* `kfP b x = |∑_{d ∈ dset b} e(dx)|` (equal to `K(x)` for `b = false` and to `1` for `b = true`),
  the weights `WtP` and the digit-sum identity `norm_sum_pw`, the factorization `WtP_add`.
-/

namespace ZeroFreePowers

open Finset

/-! ### Patterns and counts -/

/-- The shifted pattern `i ↦ p (w + i)`. -/
def psh {α : Type*} (p : ℕ → α) (w : ℕ) : ℕ → α := fun i => p (w + i)

@[simp] lemma psh_apply {α : Type*} (p : ℕ → α) (w i : ℕ) : psh p w i = p (w + i) := rfl

lemma psh_psh {α : Type*} (p : ℕ → α) (a b : ℕ) : psh (psh p a) b = psh p (a + b) := by
  funext i; simp [psh, Nat.add_assoc]

/-- The number of `i < m` with `bad (p i)`. -/
def cntB {α : Type*} (bad : α → Bool) (p : ℕ → α) (m : ℕ) : ℕ :=
  ((range m).filter (fun i => bad (p i) = true)).card

/-- The number of `i < m` with `p i`. -/
abbrev cnt (p : ℕ → Bool) (m : ℕ) : ℕ := cntB id p m

lemma cntB_zero {α : Type*} (bad : α → Bool) (p : ℕ → α) : cntB bad p 0 = 0 := by
  simp [cntB]

lemma cntB_succ {α : Type*} (bad : α → Bool) (p : ℕ → α) (m : ℕ) :
    cntB bad p (m + 1) = cntB bad p m + if bad (p m) = true then 1 else 0 := by
  unfold cntB
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

lemma cntB_add {α : Type*} (bad : α → Bool) (p : ℕ → α) (w m : ℕ) :
    cntB bad p (w + m) = cntB bad p w + cntB bad (psh p w) m := by
  induction m with
  | zero => simp [cntB_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, cntB_succ, ih, cntB_succ, psh_apply]
    ring

lemma cntB_eq_zero_iff {α : Type*} (bad : α → Bool) (p : ℕ → α) (m : ℕ) :
    cntB bad p m = 0 ↔ ∀ i < m, bad (p i) = false := by
  unfold cntB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi
    have := h (Finset.mem_range.2 hi)
    simpa using this
  · intro h i hi
    rw [h i (Finset.mem_range.1 hi)]
    simp

lemma cntB_mono {α : Type*} (bad : α → Bool) (p : ℕ → α) {m m' : ℕ} (h : m ≤ m') :
    cntB bad p m ≤ cntB bad p m' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cntB_add]
  omega

lemma cntB_le_self {α : Type*} (bad : α → Bool) (p : ℕ → α) (m : ℕ) : cntB bad p m ≤ m := by
  unfold cntB
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma cnt_or_le (pa pz : ℕ → Bool) (m : ℕ) :
    cnt (fun i => pa i || pz i) m ≤ cnt pa m + cnt pz m := by
  unfold cnt cntB
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, id, Bool.or_eq_true] at hi ⊢
  rcases hi.2 with h | h
  · exact Or.inl ⟨hi.1, h⟩
  · exact Or.inr ⟨hi.1, h⟩

lemma cnt_psh_le (p : ℕ → Bool) (w m : ℕ) : cnt (psh p w) m ≤ cnt p (w + m) := by
  unfold cnt
  rw [cntB_add]
  omega

/-- Reflecting a window does not increase the count. -/
lemma cnt_refl_le (p : ℕ → Bool) {m N : ℕ} (h : m ≤ N) :
    cnt (fun i => p (N - 1 - i)) m ≤ cnt p N := by
  unfold cnt cntB
  apply Finset.card_le_card_of_injOn (fun i => N - 1 - i)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, id, Set.mem_ofPred_eq] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro i hi i' hi' hii'
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
    simp only at hii'
    omega

/-! ### The induction over marked positions -/

/-- **Induction over marked positions.** -/
theorem pattern_induction {α : Type*} (bad : α → Bool) (Φ : (ℕ → α) → ℕ → ℝ → Prop)
    {C₀ C₁ μ : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hμ : 1 ≤ μ)
    (hmono : ∀ p m B B', Φ p m B → B ≤ B' → Φ p m B')
    (hbase : ∀ p m, (∀ i < m, bad (p i) = false) → Φ p m (C₀ * μ ^ m))
    (hone : ∀ p, Φ p 1 C₁)
    (hcat : ∀ p w m B₁ B₂, 0 ≤ B₁ → 0 ≤ B₂ → Φ p w B₁ → Φ (psh p w) m B₂ →
      Φ p (w + m) (B₁ * B₂)) :
    ∀ m p, Φ p m ((C₀ * C₁) ^ (cntB bad p m + 1) * μ ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p
  have hK : 1 ≤ C₀ * C₁ := one_le_mul_of_one_le_of_one_le hC₀ hC₁
  by_cases hall : ∀ i < m, bad (p i) = false
  · apply hmono _ _ _ _ (hbase p m hall)
    rw [(cntB_eq_zero_iff bad p m).2 hall, zero_add, pow_one]
    have : C₀ ≤ C₀ * C₁ := le_mul_of_one_le_right (by linarith) hC₁
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · classical
    have hex : ∃ i, i < m ∧ bad (p i) = true := by
      push Not at hall
      obtain ⟨i, hi, h⟩ := hall
      exact ⟨i, hi, by simpa using h⟩
    set i := Nat.find hex with hidef
    have hi1 : i < m ∧ bad (p i) = true := Nat.find_spec hex
    have hi2 : ∀ i' < i, bad (p i') = false := by
      intro i' h'
      have h1 := Nat.find_min hex h'
      simp only [not_and] at h1
      have : ¬ bad (p i') = true := h1 (by omega)
      simpa using this
    set k := m - i - 1 with hk
    have hm : m = i + (1 + k) := by omega
    have h1 : Φ p i (C₀ * μ ^ i) := hbase p i hi2
    have h2 : Φ (psh p i) 1 C₁ := hone _
    have h3 := ih k (by omega) (psh (psh p i) 1)
    have h23 := hcat (psh p i) 1 k C₁ _ (by linarith) (by positivity) h2 h3
    have h123 := hcat p i (1 + k) _ _ (by positivity) (by positivity) h1 h23
    rw [← hm] at h123
    apply hmono _ _ _ _ h123
    have hc : cntB bad p m = 1 + cntB bad (psh (psh p i) 1) k := by
      rw [hm, cntB_add, cntB_add, (cntB_eq_zero_iff bad p i).2 hi2]
      have : cntB bad (psh p i) 1 = 1 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, cntB_succ, cntB_zero]
        simp [hi1.2]
      omega
    rw [hc]
    set c := cntB bad (psh (psh p i) 1) k
    have hμk : μ ^ i * μ ^ k ≤ μ ^ m := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hμ (by omega)
    calc C₀ * μ ^ i * (C₁ * ((C₀ * C₁) ^ (c + 1) * μ ^ k))
        = (C₀ * C₁) ^ (1 + c + 1) * (μ ^ i * μ ^ k) := by ring
      _ ≤ (C₀ * C₁) ^ (1 + c + 1) * μ ^ m :=
          mul_le_mul_of_nonneg_left hμk (by positivity)

/-! ### Words with prescribed zeros -/

/-- The `m`-digit words whose zero digits below `m` are exactly the positions marked by `p`. -/
def pw (p : ℕ → Bool) (m : ℕ) : Finset ℕ :=
  (range (10 ^ m)).filter (fun v => ∀ i < m, (digit v i = 0 ↔ p i = true))

lemma mem_pw {p : ℕ → Bool} {m v : ℕ} :
    v ∈ pw p m ↔ v < 10 ^ m ∧ ∀ i < m, (digit v i = 0 ↔ p i = true) := by
  unfold pw
  rw [Finset.mem_filter, Finset.mem_range]

lemma pw_eq_zfw {p : ℕ → Bool} {m : ℕ} (h : ∀ i < m, p i = false) : pw p m = zfw m := by
  ext v
  rw [mem_pw, mem_zfw]
  unfold ZeroFreeWord
  constructor
  · rintro ⟨hv, hd⟩
    refine ⟨hv, fun i hi h0 => ?_⟩
    have := (hd i hi).1 h0
    rw [h i hi] at this
    exact absurd this (by simp)
  · rintro ⟨hv, hd⟩
    refine ⟨hv, fun i hi => ⟨fun h0 => absurd h0 (hd i hi), fun hp => ?_⟩⟩
    rw [h i hi] at hp
    exact absurd hp (by simp)

lemma mem_pw_add {p : ℕ → Bool} {w m v : ℕ} :
    v ∈ pw p (w + m) ↔ v % 10 ^ w ∈ pw p w ∧ v / 10 ^ w ∈ pw (psh p w) m := by
  simp only [mem_pw]
  constructor
  · rintro ⟨hv, hd⟩
    refine ⟨⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩⟩
    · rw [digit_mod_pow hi]
      exact hd i (by omega)
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm m]
      exact hv
    · rw [digit_div_pow, psh_apply]
      exact hd (w + i) (by omega)
  · rintro ⟨⟨_, h1⟩, ⟨hlt, h2⟩⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm m] at hlt
      exact hlt
    · rcases lt_or_ge i w with hiw | hiw
      · rw [← digit_mod_pow hiw]
        exact h1 i hiw
      · have := h2 (i - w) (by omega)
        rwa [digit_div_pow, psh_apply, show w + (i - w) = i by omega] at this

/-- Sums over `pw p (w + m)` split into a low block and a high block. -/
lemma sum_pw_add {M : Type*} [AddCommMonoid M] (p : ℕ → Bool) (w m : ℕ) (f : ℕ → M) :
    ∑ v ∈ pw p (w + m), f v = ∑ v₁ ∈ pw p w, ∑ v₂ ∈ pw (psh p w) m, f (v₁ + 10 ^ w * v₂) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun q => q.1 + 10 ^ w * q.2) (fun v => (v % 10 ^ w, v / 10 ^ w))
  · intro q hq
    simp only [Finset.mem_product] at hq
    have hlt := (mem_pw.1 hq.1).1
    rw [mem_pw_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    exact hq
  · intro v hv
    simp only [Finset.mem_product]
    exact mem_pw_add.1 hv
  · intro q hq
    simp only [Finset.mem_product] at hq
    have hlt := (mem_pw.1 hq.1).1
    ext
    · show (q.1 + 10 ^ w * q.2) % 10 ^ w = q.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · show (q.1 + 10 ^ w * q.2) / 10 ^ w = q.2
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · intro v _
    exact Nat.mod_add_div v (10 ^ w)
  · intro q _
    rfl

/-- The digits allowed at a position: `{0}` if marked, `{1, …, 9}` otherwise. -/
def dset (b : Bool) : Finset ℕ := if b then {0} else Icc 1 9

lemma pw_one (p : ℕ → Bool) : pw p 1 = dset (p 0) := by
  ext v
  rw [mem_pw]
  unfold dset
  have hd : ∀ v, v < 10 → digit v 0 = v := fun v hv => by rw [digit_zero, Nat.mod_eq_of_lt hv]
  cases hp : p 0
  · simp only [Bool.false_eq_true, if_false, Finset.mem_Icc]
    constructor
    · rintro ⟨hv, h⟩
      have := h 0 (by norm_num)
      rw [hp, hd v (by simpa using hv)] at this
      simp at this
      omega
    · intro h
      refine ⟨by norm_num; omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rw [hp, hd v (by omega)]
      simp
      omega
  · simp only [if_true, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, h⟩
      have := h 0 (by norm_num)
      rw [hp, hd v (by simpa using hv)] at this
      simpa using this
    · rintro rfl
      refine ⟨by norm_num, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      simp [hp, digit]

/-- Sums over `pw p (m + 1)` by the units digit. -/
lemma sum_pw_succ {M : Type*} [AddCommMonoid M] (p : ℕ → Bool) (m : ℕ) (f : ℕ → M) :
    ∑ v ∈ pw p (m + 1), f v = ∑ d ∈ dset (p 0), ∑ v ∈ pw (psh p 1) m, f (d + 10 * v) := by
  rw [Nat.add_comm, sum_pw_add, pw_one, pow_one]

/-! ### Digit sums with prescribed zeros -/

/-- `kfP b x = |∑_{d ∈ dset b} e(dx)|`. -/
noncomputable def kfP (b : Bool) (x : ℝ) : ℝ := ‖∑ d ∈ dset b, ex ((d : ℝ) * x)‖

lemma kfP_false (x : ℝ) : kfP false x = Kf x := by
  simp [kfP, dset, Kf]

lemma kfP_true (x : ℝ) : kfP true x = 1 := by
  simp [kfP, dset, ex_zero]

lemma kfP_nonneg (b : Bool) (x : ℝ) : 0 ≤ kfP b x := norm_nonneg _

lemma kfP_le_nine (b : Bool) (x : ℝ) : kfP b x ≤ 9 := by
  cases b
  · rw [kfP_false]; exact Kf_le_nine x
  · rw [kfP_true]; norm_num

lemma kfP_add_natCast (b : Bool) (x : ℝ) (n : ℕ) : kfP b (x + n) = kfP b x := by
  cases b
  · rw [kfP_false, kfP_false, Kf_add_natCast]
  · rw [kfP_true, kfP_true]

/-- **The product formula with prescribed zeros.** -/
lemma sum_pw_ex (p : ℕ → Bool) (m : ℕ) (x : ℝ) :
    ∑ v ∈ pw p m, ex (x * v) = ∏ i ∈ range m, ∑ d ∈ dset (p i), ex ((d : ℝ) * (x * 10 ^ i)) := by
  induction m generalizing p x with
  | zero =>
    rw [show pw p 0 = {0} by ext v; simp [mem_pw]]
    simp [ex_zero]
  | succ m ih =>
    rw [sum_pw_succ, Finset.prod_range_succ']
    have h : ∀ d : ℕ, ∑ v ∈ pw (psh p 1) m, ex (x * ((d + 10 * v : ℕ) : ℝ)) =
        ex ((d : ℝ) * (x * 10 ^ 0)) * ∑ v ∈ pw (psh p 1) m, ex ((10 * x) * v) := by
      intro d
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [← ex_add]
      congr 1
      push_cast
      ring
    simp_rw [h, ih (psh p 1) (10 * x), ← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [psh_apply, Nat.add_comm 1 i]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    rw [pow_succ]
    ring

/-- The weights `W_m(z, t)` with the factor at marked positions replaced by `1/10`. -/
noncomputable def WtP (q : ℕ → Bool) (m z : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ range m, kfP (q i) ((z + t) / 10 ^ (i + 1)) / 10

lemma WtP_eq_Wt {q : ℕ → Bool} {m : ℕ} (h : ∀ i < m, q i = false) (z : ℕ) (t : ℝ) :
    WtP q m z t = Wt m z t := by
  unfold WtP Wt
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi), kfP_false]

lemma WtP_nonneg (q : ℕ → Bool) (m z : ℕ) (t : ℝ) : 0 ≤ WtP q m z t :=
  Finset.prod_nonneg fun i _ => div_nonneg (kfP_nonneg _ _) (by norm_num)

lemma WtP_le_pow (q : ℕ → Bool) (m z : ℕ) (t : ℝ) : WtP q m z t ≤ (9 / 10) ^ m := by
  unfold WtP
  calc ∏ i ∈ range m, kfP (q i) ((z + t) / 10 ^ (i + 1)) / 10
      ≤ ∏ _i ∈ range m, (9 / 10 : ℝ) := by
        apply Finset.prod_le_prod (fun i _ => div_nonneg (kfP_nonneg _ _) (by norm_num))
        intro i _
        have := kfP_le_nine (q i) ((z + t) / 10 ^ (i + 1))
        linarith
    _ = (9 / 10) ^ m := by rw [Finset.prod_const, Finset.card_range]

lemma WtP_le_one (q : ℕ → Bool) (m z : ℕ) (t : ℝ) : WtP q m z t ≤ 1 :=
  (WtP_le_pow q m z t).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma WtP_zero (q : ℕ → Bool) (z : ℕ) (t : ℝ) : WtP q 0 z t = 1 := by simp [WtP]

/-- **Digit sums with prescribed zeros.** -/
theorem norm_sum_pw (p : ℕ → Bool) (m h : ℕ) (t : ℝ) :
    ‖∑ v ∈ pw p m, ex ((h + t) / 10 ^ m * v)‖ = 10 ^ m * WtP (fun i => p (m - 1 - i)) m h t := by
  rw [sum_pw_ex, norm_prod]
  have h1 : ∀ i ∈ range m, ‖∑ d ∈ dset (p i), ex ((d : ℝ) * ((h + t) / 10 ^ m * 10 ^ i))‖
      = kfP (p i) ((h + t) / 10 ^ m * 10 ^ i) := fun _ _ => rfl
  rw [Finset.prod_congr rfl h1]
  have h2 : 10 ^ m * WtP (fun i => p (m - 1 - i)) m h t =
      ∏ i ∈ range m, kfP (p (m - 1 - i)) ((h + t) / 10 ^ (i + 1)) := by
    unfold WtP
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    field_simp
  rw [h2, ← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
  congr 2
  omega

/-- **The factorization (2.3) with prescribed zeros.** -/
theorem WtP_add (q : ℕ → Bool) (w m z₁ z₂ : ℕ) (t : ℝ) :
    WtP q (w + m) (z₁ + 10 ^ w * z₂) t = WtP q w z₁ t * WtP (psh q w) m z₂ ((z₁ + t) / 10 ^ w) := by
  unfold WtP
  rw [Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    have : ((z₁ + 10 ^ w * z₂ : ℕ) + t) / (10 : ℝ) ^ (i + 1) =
        (z₁ + t) / 10 ^ (i + 1) + ((10 ^ (w - (i + 1)) * z₂ : ℕ) : ℝ) := by
      push_cast
      rw [show (10 : ℝ) ^ w = 10 ^ (w - (i + 1)) * 10 ^ (i + 1) by
        rw [← pow_add]; congr 1; omega]
      field_simp
      ring
    rw [this, kfP_add_natCast]
  · apply Finset.prod_congr rfl
    intro i _
    rw [psh_apply]
    congr 2
    push_cast
    rw [pow_add]
    field_simp
    ring

end ZeroFreePowers
