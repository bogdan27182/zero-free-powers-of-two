import ZeroFreePowers.RealSetsH
import Mathlib.Analysis.Real.OfDigits

/-!
# Section 7: lower bounds for `F` and `G` — digit sets

For a set `W` of at least two zero-free `L`-digit words (excluding `10^L - 1`) the numbers
`y = 1.w₀w₁w₂…` with all blocks `wᵢ ∈ W` form the image of `Φ : (ℕ → Fin |W|) → ℝ`. The map sending
`Φ(x)` to the base-`|W|` number with digits `x` is Hölder with exponent `log_{10^L} |W|` and onto
`[0, 1]`, so `dim_H (range Φ) ≥ log_{10^L} |W|` (`dimH_range_PhiB_ge`).

The decimal (floor) digits of `Φ(x)` are those of the blocks (`floor_PhiB`, `fracZF_PhiB`); with
pair-free blocks not ending in `5` they avoid `51, 52, 53, 54` (`pairFree_PhiB`), and then `2Φ(x)`
also has nonzero fractional digits (`fracZF_two_mul`).
-/

namespace ZeroFreePowers

open Finset Filter Topology

/-! ### Concatenating digit words -/

lemma digit_append {L Q w : ℕ} (hw : w < 10 ^ L) (i : ℕ) :
    digit (10 ^ L * Q + w) i = if i < L then digit w i else digit Q (i - L) := by
  split_ifs with hi
  · unfold digit
    have e : 10 ^ L * Q + w = w + 10 ^ i * (10 ^ (L - i) * Q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity)]
    obtain ⟨t, ht⟩ : ∃ t, L - i = t + 1 := ⟨L - i - 1, by omega⟩
    rw [ht, pow_succ, show w / 10 ^ i + 10 ^ t * 10 * Q = w / 10 ^ i + 10 * (10 ^ t * Q) by ring,
      Nat.add_mul_mod_self_left]
  · push Not at hi
    have h1 : (10 ^ L * Q + w) / 10 ^ L = Q := by
      rw [add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add]
    have := digit_div_pow (10 ^ L * Q + w) L (i - L)
    rw [h1, Nat.add_sub_cancel' hi] at this
    exact this.symm

lemma zeroFreeWord_append {a L Q w : ℕ} (hQ : ZeroFreeWord a Q) (hw : ZeroFreeWord L w) :
    ZeroFreeWord (a + L) (10 ^ L * Q + w) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := hQ.1
    have h2 := hw.1
    calc 10 ^ L * Q + w < 10 ^ L * Q + 10 ^ L := by omega
      _ = 10 ^ L * (Q + 1) := by ring
      _ ≤ 10 ^ L * 10 ^ a := Nat.mul_le_mul_left _ h1
      _ = 10 ^ (a + L) := by rw [pow_add]; ring
  · rw [digit_append hw.1]
    split_ifs with h
    · exact hw.2 i h
    · exact hQ.2 (i - L) (by omega)

lemma append_mod_ten {L Q w : ℕ} (hL : 1 ≤ L) : (10 ^ L * Q + w) % 10 = w % 10 := by
  obtain ⟨t, rfl⟩ : ∃ t, L = t + 1 := ⟨L - 1, by omega⟩
  rw [show 10 ^ (t + 1) * Q + w = w + 10 * (10 ^ t * Q) by ring, Nat.add_mul_mod_self_left]

lemma noPair_append {L Q w : ℕ} (hw : w < 10 ^ L) (hQ : NoPair Q) (hw' : NoPair w)
    (hQ5 : Q % 10 ≠ 5) : NoPair (10 ^ L * Q + w) := by
  intro i h5
  rw [digit_append hw] at h5 ⊢
  by_cases h1 : i + 1 < L
  · rw [if_pos h1] at h5
    rw [if_pos (by omega : i < L)]
    exact hw' i h5
  · by_cases h2 : i + 1 = L
    · rw [if_neg (by omega), show i + 1 - L = 0 by omega, digit_zero] at h5
      exact absurd h5 hQ5
    · rw [if_neg h1] at h5
      rw [if_neg (by omega : ¬ i < L)]
      exact hQ (i - L) (by rw [show i - L + 1 = i + 1 - L by omega]; exact h5)

/-! ### Block alphabets and the map `Φ` -/

/-- A block alphabet: at least two zero-free `L`-digit words, none equal to `10^L - 1`. -/
structure BlockAlphabet (L : ℕ) (W : Finset ℕ) : Prop where
  pos : 1 ≤ L
  two : 2 ≤ W.card
  word : ∀ w ∈ W, ZeroFreeWord L w
  lt : ∀ w ∈ W, w + 1 < 10 ^ L

/-- The `i`-th word of `W`. -/
noncomputable def blk (W : Finset ℕ) (i : Fin W.card) : ℕ := (W.equivFin.symm i : ℕ)

lemma blk_mem (W : Finset ℕ) (i : Fin W.card) : blk W i ∈ W := (W.equivFin.symm i).2

lemma blk_injective (W : Finset ℕ) : Function.Injective (blk W) := fun _ _ h =>
  W.equivFin.symm.injective (Subtype.ext h)

/-- The digits of `Φ(x)` in base `10^L`. -/
noncomputable def bdig (L : ℕ) (W : Finset ℕ) (x : ℕ → Fin W.card) : ℕ → Fin (10 ^ L) :=
  fun k => ⟨blk W (x k) % 10 ^ L, Nat.mod_lt _ (by positivity)⟩

lemma bdig_val {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) (k : ℕ) :
    (bdig L W x k).val = blk W (x k) :=
  Nat.mod_eq_of_lt (by have := hW.lt _ (blk_mem W (x k)); omega)

/-- `Φ(x) = 1.w_{x₀}w_{x₁}…`. -/
noncomputable def PhiB (L : ℕ) (W : Finset ℕ) (x : ℕ → Fin W.card) : ℝ :=
  1 + Real.ofDigits (bdig L W x)

lemma blk_ge_tenth {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (i : Fin W.card) :
    (10 : ℝ) ^ L ≤ 10 * blk W i := by
  have hw := (hW.word _ (blk_mem W i)).repunit_le
  have hr := nine_mul_repunit L
  have hrep : 1 ≤ repunit L := le_trans (by have := hW.pos; omega) (le_repunit_self L)
  have : 10 ^ L ≤ 10 * blk W i := by omega
  exact_mod_cast this

lemma ofDigits_bdig_ge {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    1 / 10 ≤ Real.ofDigits (bdig L W x) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one]
  have h0 : 0 ≤ (((10 ^ L : ℕ) : ℝ) ^ 1)⁻¹ * Real.ofDigits (fun i => bdig L W x (i + 1)) :=
    mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
  have h1 : 1 / 10 ≤ Real.ofDigitsTerm (bdig L W x) 0 := by
    unfold Real.ofDigitsTerm
    rw [bdig_val hW]
    push_cast
    rw [pow_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [blk_ge_tenth hW (x 0)]
  linarith

lemma ofDigits_bdig_lt {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    Real.ofDigits (bdig L W x) ≤ 1 - ((10 : ℝ) ^ L)⁻¹ := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one]
  have h1 := Real.ofDigits_le_one (fun i => bdig L W x (i + 1))
  have hlt := hW.lt _ (blk_mem W (x 0))
  have hlt' : (blk W (x 0) : ℝ) + 1 + 1 ≤ (10 : ℝ) ^ L := by exact_mod_cast hlt
  unfold Real.ofDigitsTerm
  rw [bdig_val hW]
  push_cast
  rw [pow_one]
  have hB : (0 : ℝ) < 10 ^ L := by positivity
  have : (blk W (x 0) : ℝ) * ((10 : ℝ) ^ L)⁻¹ ≤ 1 - 2 * ((10 : ℝ) ^ L)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hB, sub_mul, mul_assoc, inv_mul_cancel₀ hB.ne']
    linarith
  nlinarith [inv_pos.2 hB]

/-- Separation: if `x, x'` agree before index `k` and `w_{x_k} > w_{x'_k}`, then
`Φ(x) - Φ(x') ≥ 10^{-L(k+1)}/10`. -/
lemma PhiB_sep {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) {x x' : ℕ → Fin W.card} {k : ℕ}
    (hpre : ∀ i < k, x i = x' i) (hk : blk W (x' k) < blk W (x k)) :
    (((10 : ℝ) ^ L) ^ (k + 1))⁻¹ / 10 ≤ PhiB L W x - PhiB L W x' := by
  unfold PhiB
  rw [Real.ofDigits_eq_sum_add_ofDigits (bdig L W x) (k + 1),
    Real.ofDigits_eq_sum_add_ofDigits (bdig L W x') (k + 1), Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hsum : ∑ i ∈ range k, Real.ofDigitsTerm (bdig L W x) i =
      ∑ i ∈ range k, Real.ofDigitsTerm (bdig L W x') i :=
    Finset.sum_congr rfl fun i hi => by
      simp [Real.ofDigitsTerm, bdig, hpre i (Finset.mem_range.1 hi)]
  rw [hsum]
  have hT : 1 / 10 ≤ Real.ofDigits (fun i => bdig L W x (i + (k + 1))) :=
    ofDigits_bdig_ge hW (fun i => x (i + (k + 1)))
  have hT' := Real.ofDigits_le_one (fun i => bdig L W x' (i + (k + 1)))
  set c : ℝ := (((10 ^ L : ℕ) : ℝ) ^ (k + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hΔ : (1 : ℝ) ≤ (blk W (x k) : ℝ) - blk W (x' k) := by
    have h : blk W (x' k) + 1 ≤ blk W (x k) := hk
    have h' : ((blk W (x' k) : ℕ) : ℝ) + 1 ≤ (blk W (x k) : ℝ) := by exact_mod_cast h
    linarith
  have ht : Real.ofDigitsTerm (bdig L W x) k - Real.ofDigitsTerm (bdig L W x') k =
      ((blk W (x k) : ℝ) - blk W (x' k)) * c := by
    simp only [Real.ofDigitsTerm, bdig_val hW]
    rw [hc]
    ring
  have hcc : (((10 : ℝ) ^ L) ^ (k + 1))⁻¹ = c := by rw [hc]; push_cast; rfl
  rw [hcc]
  nlinarith

/-- Distinct sequences give points at distance at least `10^{-L(k+1)}/10`, `k` the first index
of difference. -/
lemma PhiB_dist {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) {x x' : ℕ → Fin W.card}
    (hxx : x ≠ x') :
    ∃ k, (∀ i < k, x i = x' i) ∧
      (((10 : ℝ) ^ L) ^ (k + 1))⁻¹ / 10 ≤ |PhiB L W x - PhiB L W x'| := by
  classical
  have hex : ∃ i, x i ≠ x' i := by
    by_contra h
    push Not at h
    exact hxx (funext h)
  have hpre : ∀ i < Nat.find hex, x i = x' i := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  refine ⟨Nat.find hex, hpre, ?_⟩
  have hne : blk W (x (Nat.find hex)) ≠ blk W (x' (Nat.find hex)) := fun h =>
    Nat.find_spec hex (blk_injective W h)
  rcases lt_or_gt_of_ne hne with h | h
  · have := PhiB_sep hW (fun i hi => (hpre i hi).symm) h
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  · exact (PhiB_sep hW hpre h).trans (le_abs_self _)

/-- `Ψ(x)`: the digits `x` read in base `|W|`. -/
noncomputable def Psi (W : Finset ℕ) (x : ℕ → Fin W.card) : ℝ := Real.ofDigits x

lemma Psi_holder {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x x' : ℕ → Fin W.card) :
    |Psi W x - Psi W x'| ≤ (10 * (10 : ℝ) ^ L) ^ (Real.logb ((10 : ℝ) ^ L) W.card) *
      |PhiB L W x - PhiB L W x'| ^ (Real.logb ((10 : ℝ) ^ L) W.card) := by
  set B : ℝ := (10 : ℝ) ^ L with hBdef
  set r := Real.logb B W.card with hr
  have hB : 1 < B := one_lt_pow₀ (by norm_num) (by have := hW.pos; omega)
  have hN : (2 : ℝ) ≤ W.card := by exact_mod_cast hW.two
  have hr0 : 0 ≤ r := Real.logb_nonneg hB (by linarith)
  by_cases hxx : x = x'
  · subst hxx
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨k, hpre, hd⟩ := PhiB_dist hW hxx
  have h1 : |Psi W x - Psi W x'| ≤ (((W.card : ℕ) : ℝ) ^ k)⁻¹ :=
    Real.abs_ofDigits_sub_ofDigits_le hpre
  have hNk : (((W.card : ℕ) : ℝ) ^ k)⁻¹ = ((B ^ k)⁻¹) ^ r := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast B k, ← Real.rpow_mul (by linarith),
      mul_comm, Real.rpow_mul (by linarith), hr,
      Real.rpow_logb (by linarith) hB.ne' (by linarith), Real.rpow_natCast]
  have h2 : (B ^ k)⁻¹ ≤ 10 * B * |PhiB L W x - PhiB L W x'| := by
    have e : (B ^ k)⁻¹ = 10 * B * ((B ^ (k + 1))⁻¹ / 10) := by
      rw [pow_succ]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc |Psi W x - Psi W x'| ≤ (((W.card : ℕ) : ℝ) ^ k)⁻¹ := h1
    _ = ((B ^ k)⁻¹) ^ r := hNk
    _ ≤ (10 * B * |PhiB L W x - PhiB L W x'|) ^ r :=
        Real.rpow_le_rpow (by positivity) h2 hr0
    _ = (10 * B) ^ r * |PhiB L W x - PhiB L W x'| ^ r :=
        Real.mul_rpow (by positivity) (abs_nonneg _)

/-- **Dimension of a block set:** `dim_H (range Φ) ≥ log_{10^L} |W|`. -/
theorem dimH_range_PhiB_ge {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) :
    ENNReal.ofReal (Real.logb ((10 : ℝ) ^ L) W.card) ≤ dimH (Set.range (PhiB L W)) := by
  set B : ℝ := (10 : ℝ) ^ L with hBdef
  set r := Real.logb B W.card with hr
  have hB : 1 < B := one_lt_pow₀ (by norm_num) (by have := hW.pos; omega)
  have hN : (2 : ℝ) ≤ W.card := by exact_mod_cast hW.two
  have hr0 : 0 < r := Real.logb_pos hB (by linarith)
  set rN : NNReal := ⟨r, hr0.le⟩ with hrN
  set C : NNReal := Real.toNNReal ((10 * B) ^ r) with hC
  have : Nonempty (ℕ → Fin W.card) := ⟨fun _ => ⟨0, by have := hW.two; omega⟩⟩
  have hinj : Function.Injective (PhiB L W) := fun x x' h => by
    by_contra hxx
    obtain ⟨k, -, hd⟩ := PhiB_dist hW hxx
    rw [h, sub_self, abs_zero] at hd
    have : 0 < (((10 : ℝ) ^ L) ^ (k + 1))⁻¹ / 10 := by positivity
    linarith
  set f : ℝ → ℝ := fun y => Psi W (Function.invFun (PhiB L W) y) with hfdef
  have hf : ∀ x, f (PhiB L W x) = Psi W x := fun x => by
    simp only [hfdef, Function.leftInverse_invFun hinj x]
  have hhold : HolderOnWith C rN f (Set.range (PhiB L W)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    rw [hf, hf, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have := Psi_holder hW x x'
    calc ENNReal.ofReal |Psi W x - Psi W x'|
        ≤ ENNReal.ofReal ((10 * B) ^ r * |PhiB L W x - PhiB L W x'| ^ r) :=
          ENNReal.ofReal_le_ofReal this
      _ = (C : ENNReal) * ENNReal.ofReal |PhiB L W x - PhiB L W x'| ^ (rN : ℝ) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
          rfl
  have himg : f '' Set.range (PhiB L W) = Set.range (Psi W) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hf x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨PhiB L W x, ⟨x, rfl⟩, hf x⟩
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.range (Psi W) := by
    intro z hz
    obtain ⟨x, -, hx⟩ := Real.ofDigits_SurjOn (b := W.card) (by have := hW.two; omega) hz
    exact ⟨x, hx⟩
  have h1 : (1 : ENNReal) ≤ dimH (Set.range (Psi W)) := by
    have hI := Real.dimH_of_nonempty_interior (s := Set.Icc (0 : ℝ) 1)
      (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
    rw [Module.finrank_self] at hI
    calc (1 : ENNReal) = dimH (Set.Icc (0 : ℝ) 1) := by rw [hI]; simp
      _ ≤ _ := dimH_mono hIcc
  have h2 := hhold.dimH_image_le (show 0 < rN from hr0)
  rw [himg] at h2
  have h3 : (1 : ENNReal) ≤ dimH (Set.range (PhiB L W)) / rN := h1.trans h2
  have hrN0 : rN ≠ 0 := fun h => hr0.ne' (by
    have := congrArg NNReal.toReal h
    exact this)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hrN0))
    (Or.inl ENNReal.coe_ne_top), one_mul] at h3
  calc ENNReal.ofReal r = (rN : ENNReal) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
    _ ≤ _ := h3

/-! ### Decimal digits of `Φ(x)` -/

/-- `Q_k = 1 w_{x₀} … w_{x_{k-1}}` as an integer. -/
noncomputable def Qb (L : ℕ) (W : Finset ℕ) (x : ℕ → Fin W.card) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 10 ^ L * Qb L W x k + blk W (x k)

lemma Qb_real {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    ∀ k, (Qb L W x k : ℝ) =
      ((10 : ℝ) ^ L) ^ k * (1 + ∑ i ∈ range k, Real.ofDigitsTerm (bdig L W x) i)
  | 0 => by simp [Qb]
  | k + 1 => by
    rw [Qb, Finset.sum_range_succ]
    push_cast
    rw [Qb_real hW x k]
    simp only [Real.ofDigitsTerm, bdig_val hW]
    push_cast
    have hB : ((10 : ℝ) ^ L) ^ (k + 1) ≠ 0 := by positivity
    have e : ((10 : ℝ) ^ L) ^ (k + 1) * (((10 : ℝ) ^ L) ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ hB
    linear_combination (-(blk W (x k) : ℝ)) * e

lemma PhiB_mul_pow {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card)
    (k : ℕ) : PhiB L W x * 10 ^ (L * k) =
      Qb L W x k + Real.ofDigits (fun i => bdig L W x (i + k)) := by
  unfold PhiB
  rw [Real.ofDigits_eq_sum_add_ofDigits (bdig L W x) k, Qb_real hW x k, pow_mul]
  push_cast
  have hB : ((10 : ℝ) ^ L) ^ k ≠ 0 := by positivity
  rw [show (1 + ((∑ i ∈ range k, Real.ofDigitsTerm (bdig L W x) i) +
      (((10 : ℝ) ^ L) ^ k)⁻¹ * Real.ofDigits (fun i => bdig L W x (i + k)))) * ((10 : ℝ) ^ L) ^ k
      = ((10 : ℝ) ^ L) ^ k * (1 + ∑ i ∈ range k, Real.ofDigitsTerm (bdig L W x) i) +
        (((10 : ℝ) ^ L) ^ k * (((10 : ℝ) ^ L) ^ k)⁻¹) *
          Real.ofDigits (fun i => bdig L W x (i + k)) by ring,
    mul_inv_cancel₀ hB, one_mul]

lemma floor_PhiB {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) (k : ℕ) :
    ⌊PhiB L W x * 10 ^ (L * k)⌋₊ = Qb L W x k := by
  rw [PhiB_mul_pow hW x k]
  have h0 := Real.ofDigits_nonneg (fun i => bdig L W x (i + k))
  have h1 : Real.ofDigits (fun i => bdig L W x (i + k)) ≤ 1 - ((10 : ℝ) ^ L)⁻¹ :=
    ofDigits_bdig_lt hW (fun i => x (i + k))
  have hB : (0 : ℝ) < ((10 : ℝ) ^ L)⁻¹ := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma zeroFreeWord_Qb {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    ∀ k, ZeroFreeWord (L * k + 1) (Qb L W x k)
  | 0 => by simp only [Qb, mul_zero, zero_add]; decide
  | k + 1 => by
    rw [Qb, show L * (k + 1) + 1 = (L * k + 1) + L by ring]
    exact zeroFreeWord_append (zeroFreeWord_Qb hW x k) (hW.word _ (blk_mem W (x k)))

lemma floor_PhiB_digit {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card)
    {j k : ℕ} (hjk : j ≤ L * k) :
    ⌊PhiB L W x * 10 ^ j⌋₊ % 10 = digit (Qb L W x k) (L * k - j) := by
  unfold digit
  rw [← floor_PhiB hW x k, floor_div_ten_pow (Nat.sub_le _ _), Nat.sub_sub_self hjk]

/-- The fractional digits of `Φ(x)` are nonzero. -/
theorem fracZF_PhiB {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    FracZF (PhiB L W x) := by
  intro j _
  have hjk : j ≤ L * j := Nat.le_mul_of_pos_left j hW.pos
  rw [floor_PhiB_digit hW x hjk]
  exact (zeroFreeWord_Qb hW x j).2 _ (by omega)

lemma PhiB_mem {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (x : ℕ → Fin W.card) :
    1 ≤ PhiB L W x ∧ PhiB L W x < 2 := by
  have h0 := Real.ofDigits_nonneg (bdig L W x)
  have h1 := ofDigits_bdig_lt hW x
  have hB : (0 : ℝ) < ((10 : ℝ) ^ L)⁻¹ := by positivity
  unfold PhiB
  constructor <;> linarith

/-- A pair-free block alphabet: blocks avoid `51, 52, 53, 54` and do not end in `5`. -/
def PairFreeAlphabet (W : Finset ℕ) : Prop := ∀ w ∈ W, NoPair w ∧ w % 10 ≠ 5

/-- The fractional digits of `y` avoid `51, 52, 53, 54`. -/
def PairFreeFrac (y : ℝ) : Prop :=
  ∀ j ≥ 1, ⌊y * 10 ^ j⌋₊ % 10 = 5 → 5 ≤ ⌊y * 10 ^ (j + 1)⌋₊ % 10

lemma noPair_one : NoPair 1 := by
  intro i h
  have : 1 / 10 ^ (i + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
  unfold digit at h
  rw [this] at h
  simp at h

lemma noPair_Qb {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (hP : PairFreeAlphabet W)
    (x : ℕ → Fin W.card) : ∀ k, NoPair (Qb L W x k) ∧ Qb L W x k % 10 ≠ 5
  | 0 => ⟨by simp only [Qb]; exact noPair_one, by simp [Qb]⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := noPair_Qb hW hP x k
    obtain ⟨h3, h4⟩ := hP _ (blk_mem W (x k))
    have hw := (hW.word _ (blk_mem W (x k))).1
    refine ⟨noPair_append hw h1 h3 h2, ?_⟩
    rw [Qb, append_mod_ten hW.pos]
    exact h4

theorem pairFree_PhiB {L : ℕ} {W : Finset ℕ} (hW : BlockAlphabet L W) (hP : PairFreeAlphabet W)
    (x : ℕ → Fin W.card) : PairFreeFrac (PhiB L W x) := by
  intro j _ h5
  have hjk : j + 1 ≤ L * (j + 1) := Nat.le_mul_of_pos_left _ hW.pos
  rw [floor_PhiB_digit hW x (le_trans (Nat.le_succ j) hjk)] at h5
  rw [floor_PhiB_digit hW x hjk]
  have hnp := (noPair_Qb hW hP x (j + 1)).1 (L * (j + 1) - (j + 1))
    (by rw [show L * (j + 1) - (j + 1) + 1 = L * (j + 1) - j by omega]; exact h5)
  have hnz := (zeroFreeWord_Qb hW x (j + 1)).2 (L * (j + 1) - (j + 1)) (by omega)
  rcases hnp with h | h
  · exact absurd h hnz
  · exact h

/-! ### Real numbers with nonzero fractional digits -/

lemma floor_add_tenth {z : ℝ} (hz : 0 ≤ z) (hF : FracZF z) (m : ℕ) :
    (⌊z * 10 ^ m⌋₊ : ℝ) + 1 / 10 ≤ z * 10 ^ m := by
  have hba : ⌊z * 10 ^ (m + 1)⌋₊ / 10 = ⌊z * 10 ^ m⌋₊ := by
    have := floor_div_ten_pow (x := z) (i := 1) (j := m + 1) (by omega)
    simpa using this
  have hb10 : ⌊z * 10 ^ (m + 1)⌋₊ % 10 ≠ 0 := hF (m + 1) (by omega)
  have hb : 10 * ⌊z * 10 ^ m⌋₊ + 1 ≤ ⌊z * 10 ^ (m + 1)⌋₊ := by omega
  have hbz : (⌊z * 10 ^ (m + 1)⌋₊ : ℝ) ≤ z * 10 ^ (m + 1) := Nat.floor_le (by positivity)
  have h : ((10 * ⌊z * 10 ^ m⌋₊ + 1 : ℕ) : ℝ) ≤ z * 10 ^ (m + 1) :=
    le_trans (by exact_mod_cast hb) hbz
  push_cast at h
  rw [pow_succ] at h
  linarith

lemma noZeroDigit_floor {z : ℝ} (hz1 : 1 ≤ z) (hz10 : z < 10) (hF : FracZF z) (m : ℕ) :
    NoZeroDigit ⌊z * 10 ^ m⌋₊ := by
  have hpos : (0 : ℝ) < 10 ^ m := by positivity
  have hlow : 10 ^ m ≤ ⌊z * 10 ^ m⌋₊ := Nat.le_floor (by
    push_cast
    exact le_mul_of_one_le_left hpos.le hz1)
  have hup : ⌊z * 10 ^ m⌋₊ < 10 ^ (m + 1) := (Nat.floor_lt (by positivity)).2 (by
    push_cast
    rw [pow_succ, mul_comm ((10 : ℝ) ^ m)]
    exact mul_lt_mul_of_pos_right hz10 hpos)
  have hw : ZeroFreeWord (m + 1) ⌊z * 10 ^ m⌋₊ := by
    refine ⟨hup, fun i hi => ?_⟩
    unfold digit
    rw [floor_div_ten_pow (by omega : i ≤ m)]
    rcases Nat.lt_or_ge i m with h | h
    · exact hF (m - i) (by omega)
    · rw [show m - i = 0 by omega, pow_zero, mul_one]
      have h1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz1)
      have h2 : ⌊z⌋₊ < 10 := (Nat.floor_lt (by linarith)).2 (by simpa using hz10)
      omega
  rw [noZeroDigit_iff]
  have hne : ⌊z * 10 ^ m⌋₊ ≠ 0 := by
    have := Nat.one_le_pow m 10 (by norm_num)
    omega
  have hlen : (Nat.digits 10 ⌊z * 10 ^ m⌋₊).length = m + 1 := by
    rw [Nat.length_digits 10 _ (by norm_num) hne, Nat.log_eq_of_pow_le_of_lt_pow hlow hup]
  rw [hlen]
  exact hw

lemma floor_two_mul {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    ⌊2 * y * 10 ^ j⌋₊ =
      2 * ⌊y * 10 ^ j⌋₊ + (if 5 ≤ ⌊y * 10 ^ (j + 1)⌋₊ % 10 then 1 else 0) := by
  have hu0 : 0 ≤ y * 10 ^ j := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = ⌊y * 10 ^ j⌋₊ := ⟨_, rfl⟩
  have h1 : (a : ℝ) ≤ y * 10 ^ j := ha ▸ Nat.floor_le hu0
  have h2 : y * 10 ^ j < a + 1 := ha ▸ Nat.lt_floor_add_one _
  obtain ⟨d, hd⟩ : ∃ d, d = ⌊10 * (y * 10 ^ j - a)⌋₊ := ⟨_, rfl⟩
  have hd0 : 0 ≤ 10 * (y * 10 ^ j - a) := by linarith
  have hd1 : (d : ℝ) ≤ 10 * (y * 10 ^ j - a) := hd ▸ Nat.floor_le hd0
  have hd2 : 10 * (y * 10 ^ j - a) < d + 1 := hd ▸ Nat.lt_floor_add_one _
  have hd10 : d < 10 := by
    have : (d : ℝ) < 10 := by linarith
    exact_mod_cast this
  have hb : ⌊y * 10 ^ (j + 1)⌋₊ = 10 * a + d := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    rw [pow_succ]
    constructor <;> linarith
  rw [hb, ← ha, show (10 * a + d) % 10 = d by omega, Nat.floor_eq_iff (by positivity)]
  split_ifs with h5
  · have : (5 : ℝ) ≤ d := by exact_mod_cast h5
    push_cast
    constructor <;> linarith
  · have : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
    push_cast
    constructor <;> linarith

/-- Doubling a number whose fractional digits are nonzero and avoid `51, 52, 53, 54` keeps the
fractional digits nonzero. -/
theorem fracZF_two_mul {y : ℝ} (hy : 0 ≤ y) (hF : FracZF y) (hP : PairFreeFrac y) :
    FracZF (2 * y) := by
  intro j hj
  rw [floor_two_mul hy j]
  have hd := hF j hj
  have h5 := hP j hj
  split_ifs with hc <;> omega

/-! ### Powers of two near a prescribed mantissa along a progression -/

lemma natCast_mul_logb_ne {k : ℕ} (hk : 0 < k) (j : ℤ) : (k : ℝ) * Real.logb 10 2 ≠ j := by
  intro h
  have h1 : (2 : ℝ) ^ k = (10 : ℝ) ^ (j : ℝ) := by
    rw [← h, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  rcases le_or_gt j 0 with hj | hj
  · have h2 : (10 : ℝ) ^ (j : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast hj)
    have h3 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
    rw [Int.cast_natCast, Real.rpow_natCast] at h1
    have h2 : 2 ^ k = 10 ^ n := by exact_mod_cast h1
    have hn : n ≠ 0 := by omega
    have h5 : 5 ∣ 2 ^ k := by rw [h2]; exact dvd_pow (by norm_num) hn
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
    omega

/-- Stepping by `γ ≠ 0` with `|γ|` below the target length reaches the target modulo one. -/
lemma exists_step {s γ c d : ℝ} (hγ : γ ≠ 0) (hcd : |γ| < d - c) :
    ∃ j : ℕ, ∃ w : ℤ, c < s + j * γ - w ∧ s + j * γ - w < d := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · rw [abs_of_neg hneg] at hcd
    have hw : ((⌊s - d⌋ - 1 : ℤ) : ℝ) + d < s := by
      have := Int.floor_le (s - d); push_cast; linarith
    set w : ℤ := ⌊s - d⌋ - 1 with hwdef
    have hx : 0 ≤ (s - d - w) / (-γ) := div_nonneg (by linarith) (by linarith)
    have h1 := Nat.floor_le hx
    have h3 := Nat.lt_floor_add_one ((s - d - w) / (-γ))
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h3
    refine ⟨⌊(s - d - w) / (-γ)⌋₊ + 1, w, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · have hw : s < c + ((⌊s - c⌋ + 1 : ℤ) : ℝ) := by
      have := Int.lt_floor_add_one (s - c); push_cast; linarith
    set w : ℤ := ⌊s - c⌋ + 1 with hwdef
    have hx : 0 ≤ (c + w - s) / γ := div_nonneg (by linarith) hpos.le
    have h1 := Nat.floor_le hx
    have h3 := Nat.lt_floor_add_one ((c + w - s) / γ)
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h3
    rw [abs_of_pos hpos] at hcd
    refine ⟨⌊(c + w - s) / γ⌋₊ + 1, w, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-- Along `n ≡ a (mod q)`, `n ≥ N`, the fractional part of `n log₁₀ 2` meets every interval. -/
lemma exists_ap_frac (a q N : ℕ) (hq : 1 ≤ q) {c d : ℝ} (hcd : c < d) :
    ∃ n ≥ N, n ≡ a [MOD q] ∧ ∃ w : ℤ,
      c < n * Real.logb 10 2 - w ∧ n * Real.logb 10 2 - w < d := by
  set θ := Real.logb 10 2 with hθ
  have hdc : 0 < d - c := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (d - c))
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  obtain ⟨j0, k, hk0, -, hkξ⟩ := Real.exists_int_int_abs_mul_sub_le ((q : ℝ) * θ) hM0
  obtain ⟨kn, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  rw [Int.cast_natCast] at hkξ
  have hkn : 0 < kn := by exact_mod_cast hk0
  set γ := (kn : ℝ) * ((q : ℝ) * θ) - j0 with hγdef
  have hγ : γ ≠ 0 := by
    intro h0
    apply natCast_mul_logb_ne (Nat.mul_pos hkn (by omega : 0 < q)) j0
    push_cast
    linarith
  have hγs : |γ| < d - c := by
    have h1 : 1 < M * (d - c) := (div_lt_iff₀ hdc).1 hM
    have h2 : 1 / ((M : ℝ) + 1) < d - c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨jj, w, h1, h2⟩ := exists_step (s := ((a + q * N : ℕ) : ℝ) * θ) hγ hγs
  refine ⟨a + q * N + q * kn * jj, ?_, ?_, w + jj * j0, ?_, ?_⟩
  · have : N ≤ q * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  · unfold Nat.ModEq
    rw [show a + q * N + q * kn * jj = a + q * (N + kn * jj) by ring, Nat.add_mul_mod_self_left]
  · push_cast at h1 ⊢
    linarith
  · push_cast at h2 ⊢
    linarith

lemma ten_rpow_logb_two (n : ℕ) : (10 : ℝ) ^ ((n : ℝ) * Real.logb 10 2) = 2 ^ n := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    (by norm_num), Real.rpow_natCast]

/-- Along `n ≡ a (mod q)`, `n ≥ N`, the mantissa `2^n/10^m` meets every interval in `[1, 2]`. -/
lemma exists_mantissa (a q N : ℕ) (hq : 1 ≤ q) {lo hi : ℝ} (hlo : 1 ≤ lo) (hlohi : lo < hi)
    (hhi : hi ≤ 2) :
    ∃ n ≥ N, n ≡ a [MOD q] ∧ ∃ m : ℕ, lo < 2 ^ n / 10 ^ m ∧ 2 ^ n / 10 ^ m < hi := by
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by linarith) hlohi
  obtain ⟨n, hn, hna, w, h1, h2⟩ := exists_ap_frac a q N hq hlog
  have hc0 : 0 ≤ Real.logb 10 lo := Real.logb_nonneg (by norm_num) hlo
  have hd1 : Real.logb 10 hi < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    norm_num
    linarith
  have hθ0 : 0 ≤ (n : ℝ) * Real.logb 10 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by norm_num))
  have hw0 : 0 ≤ w := by
    have : (-1 : ℝ) < w := by linarith
    have : (-1 : ℤ) < w := by exact_mod_cast this
    omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  refine ⟨n, hn, hna, m, ?_, ?_⟩
  all_goals
    have e : (2 : ℝ) ^ n / 10 ^ m = (10 : ℝ) ^ ((n : ℝ) * Real.logb 10 2 - ((m : ℤ) : ℝ)) := by
      rw [Real.rpow_sub (by norm_num), ten_rpow_logb_two, Int.cast_natCast, Real.rpow_natCast]
    rw [e]
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num) (by linarith : 0 < lo)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num) (by linarith : 0 < hi)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2

/-- A stage of the nested-interval construction: `[2^n/10^m, 2^n/10^m + ε]`. -/
structure Stage where
  n : ℕ
  m : ℕ
  ε : ℝ

/-- The left end `2^n / 10^m`. -/
noncomputable def Stage.lo (s : Stage) : ℝ := 2 ^ s.n / 10 ^ s.m

def StageOK (a q : ℕ) (s : Stage) : Prop :=
  s.n ≡ a [MOD q] ∧ 0 < s.ε ∧ s.ε ≤ ((10 : ℝ) ^ s.m)⁻¹ / 100 ∧ 1 < s.lo ∧ s.lo + s.ε ≤ 2

lemma stage_step (a q : ℕ) (hq : 1 ≤ q) (s : Stage) (hs : StageOK a q s) :
    ∃ s' : Stage, StageOK a q s' ∧ s.n < s'.n ∧ s.lo < s'.lo ∧ s'.lo + s'.ε ≤ s.lo + s.ε := by
  obtain ⟨-, hε0, -, hlo1, hlo2⟩ := hs
  obtain ⟨n', hn', hna', m', h1, h2⟩ := exists_mantissa a q (s.n + 1) hq (lo := s.lo)
    (hi := s.lo + s.ε / 2) hlo1.le (by linarith) (by linarith)
  have hm : min (((10 : ℝ) ^ m')⁻¹ / 100) ((s.lo + s.ε - 2 ^ n' / 10 ^ m') / 2) ≤
      (s.lo + s.ε - 2 ^ n' / 10 ^ m') / 2 := min_le_right _ _
  refine ⟨⟨n', m', min (((10 : ℝ) ^ m')⁻¹ / 100) ((s.lo + s.ε - 2 ^ n' / 10 ^ m') / 2)⟩,
    ⟨hna', lt_min (by positivity) (by linarith), min_le_left _ _, ?_, ?_⟩,
    by show s.n < n'; omega, h1, ?_⟩
  · show 1 < 2 ^ n' / 10 ^ m'
    linarith
  · show 2 ^ n' / 10 ^ m' + _ ≤ 2
    linarith
  · show 2 ^ n' / 10 ^ m' + _ ≤ s.lo + s.ε
    linarith

lemma exists_stage0 (a q : ℕ) (hq : 1 ≤ q) : ∃ s : Stage, StageOK a q s := by
  obtain ⟨n, -, hna, m, h1, h2⟩ := exists_mantissa a q 0 hq (lo := 1) (hi := 2) le_rfl
    (by norm_num) le_rfl
  have hm : min (((10 : ℝ) ^ m)⁻¹ / 100) ((2 - 2 ^ n / 10 ^ m) / 2) ≤
      (2 - 2 ^ n / 10 ^ m) / 2 := min_le_right _ _
  exact ⟨⟨n, m, min (((10 : ℝ) ^ m)⁻¹ / 100) ((2 - 2 ^ n / 10 ^ m) / 2)⟩,
    hna, lt_min (by positivity) (by linarith), min_le_left _ _, h1, by
      show 2 ^ n / 10 ^ m + _ ≤ 2
      linarith⟩

/-- The nested stages. -/
noncomputable def stageSeq (a q : ℕ) (hq : 1 ≤ q) : ℕ → {s : Stage // StageOK a q s}
  | 0 => ⟨Classical.choose (exists_stage0 a q hq), Classical.choose_spec (exists_stage0 a q hq)⟩
  | i + 1 =>
    ⟨Classical.choose (stage_step a q hq (stageSeq a q hq i).1 (stageSeq a q hq i).2),
      (Classical.choose_spec (stage_step a q hq (stageSeq a q hq i).1 (stageSeq a q hq i).2)).1⟩

lemma stageSeq_succ (a q : ℕ) (hq : 1 ≤ q) (i : ℕ) :
    (stageSeq a q hq i).1.n < (stageSeq a q hq (i + 1)).1.n ∧
      (stageSeq a q hq i).1.lo < (stageSeq a q hq (i + 1)).1.lo ∧
      (stageSeq a q hq (i + 1)).1.lo + (stageSeq a q hq (i + 1)).1.ε ≤
        (stageSeq a q hq i).1.lo + (stageSeq a q hq i).1.ε :=
  (Classical.choose_spec (stage_step a q hq (stageSeq a q hq i).1 (stageSeq a q hq i).2)).2

/-- **The multiplier `A`:** there are `A > 1` and infinitely many `n ≡ a (mod q)` with
`0 < A 10^m - 2^n ≤ 1/100` for some `m`. -/
theorem exists_A (a q : ℕ) (hq : 1 ≤ q) :
    ∃ A : ℝ, 1 < A ∧ ∀ N, ∃ n ≥ N, n ≡ a [MOD q] ∧
      ∃ m : ℕ, 0 < A * 10 ^ m - 2 ^ n ∧ A * 10 ^ m - 2 ^ n ≤ 1 / 100 := by
  set S := stageSeq a q hq with hS
  set lo : ℕ → ℝ := fun i => (S i).1.lo with hlo
  set up : ℕ → ℝ := fun i => (S i).1.lo + (S i).1.ε with hup
  have lo_mono : StrictMono lo := strictMono_nat_of_lt_succ fun i => (stageSeq_succ a q hq i).2.1
  have up_anti : Antitone up := antitone_nat_of_succ_le fun i => (stageSeq_succ a q hq i).2.2
  have lo_le_up_self : ∀ i, lo i ≤ up i := fun i => by
    have := (S i).2.2.1
    simp only [hlo, hup]
    linarith
  have lo_le_up : ∀ i j, lo i ≤ up j := by
    intro i j
    rcases le_total i j with h | h
    · exact (lo_mono.monotone h).trans (lo_le_up_self j)
    · exact (lo_le_up_self i).trans (up_anti h)
  have hbdd : BddAbove (Set.range lo) := ⟨up 0, by rintro _ ⟨i, rfl⟩; exact lo_le_up i 0⟩
  have hlo_le : ∀ i, lo i ≤ ⨆ i, lo i := fun i => le_ciSup hbdd i
  have hA_le : ∀ j, (⨆ i, lo i) ≤ up j := fun j => ciSup_le fun i => lo_le_up i j
  have hn_ge : ∀ i, i ≤ (S i).1.n := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := (stageSeq_succ a q hq i).1
      rw [← hS] at this
      omega
  refine ⟨⨆ i, lo i, lt_of_lt_of_le (S 0).2.2.2.2.1 (hlo_le 0), fun N => ?_⟩
  refine ⟨(S N).1.n, hn_ge N, (S N).2.1, (S N).1.m, ?_, ?_⟩
  all_goals
    have hpow : (0 : ℝ) < 10 ^ (S N).1.m := by positivity
    have e : (⨆ i, lo i) * 10 ^ (S N).1.m - 2 ^ (S N).1.n =
        10 ^ (S N).1.m * ((⨆ i, lo i) - lo N) := by
      simp only [hlo, Stage.lo]
      field_simp
  · rw [e]
    have hA : lo N < ⨆ i, lo i := lt_of_lt_of_le (lo_mono (Nat.lt_succ_self N)) (hlo_le (N + 1))
    exact mul_pos hpow (by linarith)
  · rw [e]
    have hA := hA_le N
    have hε := (S N).2.2.2.1
    simp only [hup] at hA
    have h1 : (⨆ i, lo i) - lo N ≤ ((10 : ℝ) ^ (S N).1.m)⁻¹ / 100 := by
      simp only [hlo] at hA ⊢
      linarith
    calc 10 ^ (S N).1.m * ((⨆ i, lo i) - lo N)
        ≤ 10 ^ (S N).1.m * (((10 : ℝ) ^ (S N).1.m)⁻¹ / 100) :=
          mul_le_mul_of_nonneg_left h1 hpow.le
      _ = 1 / 100 := by field_simp

/-! ### From digit sets to `F` and `G` -/

/-- `F` along exponents `n ≡ a (mod q)`. -/
def setFap (a q : ℕ) : Set ℝ :=
  {t | 0 < t ∧ ∀ N, ∃ n ≥ N, n ≡ a [MOD q] ∧ NoZeroDigit (vn t n)}

/-- `G` along exponents `n ≡ a (mod q)`. -/
def setGap (a q : ℕ) : Set ℝ :=
  {t | 0 < t ∧ ∀ N, ∃ n ≥ N, n ≡ a [MOD q] ∧ NoZeroDigit (vn t n) ∧ NoZeroDigit (vn t (n + 1))}

lemma setFap_subset (a q : ℕ) : setFap a q ⊆ setF := fun _ ⟨ht, h⟩ =>
  ⟨ht, fun N => let ⟨n, hn, _, hz⟩ := h N; ⟨n, hn, hz⟩⟩

lemma setGap_subset (a q : ℕ) : setGap a q ⊆ setG := fun _ ⟨ht, h⟩ =>
  ⟨ht, fun N => let ⟨n, hn, _, hz, hz'⟩ := h N; ⟨n, hn, hz, hz'⟩⟩

lemma setF_subset : setF ⊆ setFap 0 1 := fun _ ⟨ht, h⟩ =>
  ⟨ht, fun N => let ⟨n, hn, hz⟩ := h N; ⟨n, hn, Nat.modEq_one, hz⟩⟩

lemma setG_subset : setG ⊆ setGap 0 1 := fun _ ⟨ht, h⟩ =>
  ⟨ht, fun N => let ⟨n, hn, hz, hz'⟩ := h N; ⟨n, hn, Nat.modEq_one, hz, hz'⟩⟩

lemma floor_eq_of_close {z u : ℝ} (hz : 0 ≤ z) (hF : FracZF z) (m : ℕ) (h1 : u < z * 10 ^ m)
    (h2 : z * 10 ^ m - u < 1 / 10) : ⌊u⌋₊ = ⌊z * 10 ^ m⌋₊ := by
  have h3 := floor_add_tenth hz hF m
  have h4 := Nat.lt_floor_add_one (z * 10 ^ m)
  have h5 : (0 : ℝ) ≤ ⌊z * 10 ^ m⌋₊ := Nat.cast_nonneg _
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

/-- With `A` as in `exists_A`, `y/A ∈ F` (and `∈ G` if the digits of `y` avoid the pairs). -/
lemma vn_div_eq {A y : ℝ} (hA1 : 1 < A) (hy1 : 1 ≤ y) (hy2 : y < 2) (hF : FracZF y) {n m : ℕ}
    (h1 : 0 < A * 10 ^ m - 2 ^ n) (h2 : A * 10 ^ m - 2 ^ n ≤ 1 / 100) :
    vn (y / A) n = ⌊y * 10 ^ m⌋₊ ∧
      (PairFreeFrac y → vn (y / A) (n + 1) = ⌊2 * y * 10 ^ m⌋₊) := by
  have hA0 : 0 < A := by linarith
  have hyA : y / A < 2 := by rw [div_lt_iff₀ hA0]; nlinarith
  have e : y * 10 ^ m - y / A * 2 ^ n = y / A * (A * 10 ^ m - 2 ^ n) := by
    rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hA0.ne']
  have hpos : 0 < y / A * (A * 10 ^ m - 2 ^ n) := mul_pos (div_pos (by linarith) hA0) h1
  have hsmall : y / A * (A * 10 ^ m - 2 ^ n) ≤ 2 * (1 / 100) :=
    mul_le_mul hyA.le h2 h1.le (by norm_num)
  refine ⟨?_, fun hP => ?_⟩
  · unfold vn
    exact floor_eq_of_close (by linarith) hF m (by linarith) (by linarith)
  · have hF2 := fracZF_two_mul (by linarith) hF hP
    have e2 : 2 * y * 10 ^ m - y / A * 2 ^ (n + 1) = 2 * (y / A * (A * 10 ^ m - 2 ^ n)) := by
      rw [pow_succ]
      linear_combination 2 * e
    unfold vn
    exact floor_eq_of_close (by linarith) hF2 m (by linarith) (by linarith)

lemma dimH_le_of_image_div {S T : Set ℝ} {A : ℝ} (hA : 0 < A)
    (hST : (fun y => y / A) '' S ⊆ T) : dimH S ≤ dimH T := by
  have hS : (fun t => A * t) '' ((fun y => y / A) '' S) = S := by
    rw [Set.image_image]
    have : (fun y => A * (y / A)) = id := funext fun y => by
      simp only [id]
      field_simp
    rw [this, Set.image_id]
  have hlip : LipschitzWith (Real.toNNReal A) (fun t : ℝ => A * t) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA.le, ← mul_sub, abs_mul,
        abs_of_pos hA]
  calc dimH S = dimH ((fun t => A * t) '' ((fun y => y / A) '' S)) := by rw [hS]
    _ ≤ dimH ((fun y => y / A) '' S) := hlip.dimH_image_le _
    _ ≤ dimH T := dimH_mono hST

lemma logb_pow_ge {L : ℕ} (hL : 1 ≤ L) {N β K : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hN : β ^ L / K ≤ N) :
    Real.logb 10 β - Real.logb 10 K / L ≤ Real.logb ((10 : ℝ) ^ L) N := by
  have hlog : Real.log (β ^ L / K) ≤ Real.log N := Real.log_le_log (by positivity) hN
  rw [Real.log_div (by positivity) hK.ne', Real.log_pow] at hlog
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [Real.log_pow, le_div_iff₀ (by positivity)]
  have e : (Real.log β / Real.log 10 - Real.log K / Real.log 10 / L) * (L * Real.log 10) =
      L * Real.log β - Real.log K := by
    field_simp
  rw [e]
  linarith

/-- From lower bounds `ofReal r_L ≤ D` with `r_L ≥ α - c/L`, conclude `ofReal α ≤ D`. -/
lemma le_of_forall_L {D : ENNReal} {α c : ℝ} (hc : 0 ≤ c) (r : ℕ → ℝ)
    (hr : ∀ L, 1 ≤ L → α - c / L ≤ r L) (hD : ∀ L, 1 ≤ L → ENNReal.ofReal (r L) ≤ D) :
    ENNReal.ofReal α ≤ D := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨L, hLε⟩ := exists_nat_gt (c / ε)
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg hc hε'.le) hLε
    exact_mod_cast this
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsmall : c / L < ε := by
    rw [div_lt_iff₀ hL']
    rw [div_lt_iff₀ hε'] at hLε
    linarith
  calc ENNReal.ofReal α ≤ ENNReal.ofReal (r L + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith [hr L hL1])
    _ ≤ ENNReal.ofReal (r L) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (r L) + ε := by rw [ENNReal.ofReal_coe_nnreal]
    _ ≤ D + ε := by gcongr; exact hD L hL1

/-! ### The alphabet for `F` -/

/-- Zero-free `L`-digit words other than `10^L - 1`. -/
def alphF (L : ℕ) : Finset ℕ := (zfw L).filter fun w => w + 1 < 10 ^ L

lemma card_neg_lt_le_one (s : Finset ℕ) (L : ℕ) (hs : ∀ w ∈ s, w < 10 ^ L) :
    (s.filter fun w => ¬ w + 1 < 10 ^ L).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  have := hs a ha.1
  have := hs b hb.1
  omega

lemma card_alphF (L : ℕ) : 9 ^ L ≤ (alphF L).card + 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := zfw L) (fun w => w + 1 < 10 ^ L)
  have h2 := card_neg_lt_le_one (zfw L) L fun w hw => (mem_zfw.1 hw).1
  rw [card_zfw] at h
  unfold alphF
  omega

lemma blockAlphabet_alphF {L : ℕ} (hL : 1 ≤ L) : BlockAlphabet L (alphF L) where
  pos := hL
  two := by
    have := card_alphF L
    have : 9 ≤ 9 ^ L := Nat.le_self_pow (by omega) 9
    omega
  word := fun _ hw => mem_zfw.1 (Finset.mem_filter.1 hw).1
  lt := fun _ hw => (Finset.mem_filter.1 hw).2

/-- **Theorem 7.1, lower bound for `F` along a progression.** -/
theorem dimH_setFap_ge (a q : ℕ) (hq : 1 ≤ q) :
    ENNReal.ofReal (Real.logb 10 9) ≤ dimH (setFap a q) := by
  obtain ⟨A, hA1, hA⟩ := exists_A a q hq
  have hA0 : 0 < A := by linarith
  refine le_of_forall_L (Real.logb_nonneg (by norm_num) (by norm_num) : 0 ≤ Real.logb 10 2)
    (fun L => Real.logb ((10 : ℝ) ^ L) (alphF L).card) (fun L hL => ?_) (fun L hL => ?_)
  · apply logb_pow_ge hL (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 2)
    have h := card_alphF L
    have h' : ((9 ^ L : ℕ) : ℝ) ≤ (alphF L).card + 1 := by exact_mod_cast h
    have h9 : (2 : ℝ) ≤ 9 ^ L :=
      le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 9) (by omega))
    push_cast at h'
    linarith
  · have hW := blockAlphabet_alphF hL
    refine (dimH_range_PhiB_ge hW).trans (dimH_le_of_image_div hA0 ?_)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := PhiB_mem hW x
    refine ⟨div_pos (by linarith) hA0, fun N => ?_⟩
    obtain ⟨n, hn, hna, m, hm1, hm2⟩ := hA N
    refine ⟨n, hn, hna, ?_⟩
    rw [(vn_div_eq hA1 h1 h2 (fracZF_PhiB hW x) hm1 hm2).1]
    exact noZeroDigit_floor h1 (by linarith) (fracZF_PhiB hW x) m

/-! ### The alphabet for `G` -/

/-- The weight `β` on words ending in `5`, `α` on the others. -/
noncomputable def pwt (α β : ℝ) (w : ℕ) : ℝ := if w % 10 = 5 then β else α

lemma sum_pwt (α β lam : ℝ) (h1 : 8 * α + β = lam * α) (h2 : 4 * α + β = lam * β) (m : ℕ) :
    ∑ w ∈ (zfw m).filter NoPair, pwt α β w = lam ^ m * α := by
  induction m with
  | zero =>
    rw [show zfw 0 = {0} by decide, Finset.filter_singleton, if_pos noPair_zero]
    simp [pwt]
  | succ m ih =>
    have key : ∑ w ∈ (zfw (m + 1)).filter NoPair, pwt α β w =
        lam * ∑ w ∈ (zfw m).filter NoPair, pwt α β w := by
      rw [Finset.sum_filter, sum_zfw_succ, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hterm : ∀ d ∈ (Icc 1 9 : Finset ℕ), (if NoPair (d + 10 * v) then pwt α β (d + 10 * v)
          else 0) = if NoPair v then (if v % 10 = 5 → d = 0 ∨ 5 ≤ d then pwt α β d else 0)
          else 0 := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hd10 : d < 10 := by omega
        have hw : pwt α β (d + 10 * v) = pwt α β d := by
          unfold pwt
          rw [show (d + 10 * v) % 10 = d % 10 by omega]
        have hiff := noPair_add_ten_mul (v := v) hd10
        by_cases hn : NoPair v
        · by_cases h5 : (v % 10 = 5 → d = 0 ∨ 5 ≤ d)
          · rw [if_pos (hiff.2 ⟨hn, h5⟩), if_pos hn, if_pos h5, hw]
          · rw [if_neg (fun h => h5 (hiff.1 h).2), if_pos hn, if_neg h5]
        · rw [if_neg (fun h => hn (hiff.1 h).1), if_neg hn]
      rw [Finset.sum_congr rfl hterm]
      by_cases hn : NoPair v
      · simp only [hn, if_true]
        rw [sum_Icc_one_nine]
        by_cases h5 : v % 10 = 5
        · simp only [h5, true_imp_iff, pwt]
          norm_num
          linarith
        · simp only [h5, false_imp_iff, if_true, pwt]
          norm_num
          linarith
      · simp [hn]
    rw [key, ih]
    ring

lemma sum_pwt_eq (α β : ℝ) (m : ℕ) : ∑ w ∈ (zfw m).filter NoPair, pwt α β w =
    β * (((zfw m).filter NoPair).filter fun w => w % 10 = 5).card +
      α * (((zfw m).filter NoPair).filter fun w => ¬ w % 10 = 5).card := by
  unfold pwt
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

lemma bG_lt_nine : bG < 9 := by
  unfold bG
  have : Real.sqrt 65 < 9 := by
    rw [show (9 : ℝ) = Real.sqrt 81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- At least `b^m / 2` pair-free zero-free `m`-digit words do not end in `5`. -/
lemma card_nonfive_ge (m : ℕ) :
    bG ^ m / 2 ≤ ((((zfw m).filter NoPair).filter fun w => ¬ w % 10 = 5).card : ℝ) := by
  have hb8 := bG_gt
  have hb9 := bG_lt_nine
  have hsq := bG_sq
  have h1 := sum_pwt 1 (bG - 8) bG (by ring) (by nlinarith) m
  have h2 := sum_pwt 1 (-(bG - 1)) (9 - bG) (by ring) (by nlinarith) m
  rw [sum_pwt_eq] at h1 h2
  set A' := ((((zfw m).filter NoPair).filter fun w => ¬ w % 10 = 5).card : ℝ)
  set E := ((((zfw m).filter NoPair).filter fun w => w % 10 = 5).card : ℝ)
  have key : (2 * bG - 9) * A' = (bG - 1) * bG ^ m + (bG - 8) * (9 - bG) ^ m := by
    linear_combination (bG - 1) * h1 + (bG - 8) * h2
  have hT : 0 ≤ (9 - bG) ^ m := pow_nonneg (by linarith) m
  have hP : 0 < bG ^ m := pow_pos (by linarith) m
  have h3 : (2 * bG - 9) * (bG ^ m / 2) ≤ (2 * bG - 9) * A' := by
    rw [key]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ bG - 8 by linarith) hT]
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- Pair-free zero-free `L`-digit words not ending in `5`, other than `10^L - 1`. -/
noncomputable def alphG (L : ℕ) : Finset ℕ :=
  (((zfw L).filter NoPair).filter fun w => ¬ w % 10 = 5).filter fun w => w + 1 < 10 ^ L

lemma card_alphG (L : ℕ) : bG ^ L / 2 - 1 ≤ ((alphG L).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := ((zfw L).filter NoPair).filter fun w => ¬ w % 10 = 5) (fun w => w + 1 < 10 ^ L)
  have h2 := card_neg_lt_le_one (((zfw L).filter NoPair).filter fun w => ¬ w % 10 = 5) L
    fun w hw => (mem_zfw.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1).1
  have h3 := card_nonfive_ge L
  have h4 : (((((zfw L).filter NoPair).filter fun w => ¬ w % 10 = 5).card : ℕ) : ℝ) ≤
      (alphG L).card + 1 := by
    unfold alphG
    exact_mod_cast (by omega)
  linarith

lemma mem_alphG {L w : ℕ} (hw : w ∈ alphG L) :
    ZeroFreeWord L w ∧ NoPair w ∧ ¬ w % 10 = 5 ∧ w + 1 < 10 ^ L := by
  unfold alphG at hw
  simp only [Finset.mem_filter, mem_zfw] at hw
  exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2, hw.2⟩

lemma bG_pow_ge {L : ℕ} (hL : 1 ≤ L) : 8 ≤ bG ^ L := by
  have := bG_gt
  calc (8 : ℝ) ≤ bG := this.le
    _ ≤ bG ^ L := le_self_pow₀ (by linarith) (by omega)

lemma blockAlphabet_alphG {L : ℕ} (hL : 1 ≤ L) : BlockAlphabet L (alphG L) where
  pos := hL
  two := by
    have h := card_alphG L
    have h8 := bG_pow_ge hL
    have : (2 : ℝ) ≤ (alphG L).card := by linarith
    exact_mod_cast this
  word := fun _ hw => (mem_alphG hw).1
  lt := fun _ hw => (mem_alphG hw).2.2.2

lemma pairFreeAlphabet_alphG (L : ℕ) : PairFreeAlphabet (alphG L) := fun _ hw =>
  ⟨(mem_alphG hw).2.1, (mem_alphG hw).2.2.1⟩

/-- **Theorem 7.1, lower bound for `G` along a progression.** -/
theorem dimH_setGap_ge (a q : ℕ) (hq : 1 ≤ q) :
    ENNReal.ofReal (Real.logb 10 bG) ≤ dimH (setGap a q) := by
  obtain ⟨A, hA1, hA⟩ := exists_A a q hq
  have hA0 : 0 < A := by linarith
  refine le_of_forall_L (Real.logb_nonneg (by norm_num) (by norm_num) : 0 ≤ Real.logb 10 4)
    (fun L => Real.logb ((10 : ℝ) ^ L) (alphG L).card) (fun L hL => ?_) (fun L hL => ?_)
  · apply logb_pow_ge hL (by linarith [bG_gt] : (0 : ℝ) < bG) (by norm_num : (0 : ℝ) < 4)
    have h := card_alphG L
    have h8 := bG_pow_ge hL
    linarith
  · have hW := blockAlphabet_alphG hL
    have hP := pairFreeAlphabet_alphG L
    refine (dimH_range_PhiB_ge hW).trans (dimH_le_of_image_div hA0 ?_)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := PhiB_mem hW x
    have hF := fracZF_PhiB hW x
    have hPF := pairFree_PhiB hW hP x
    refine ⟨div_pos (by linarith) hA0, fun N => ?_⟩
    obtain ⟨n, hn, hna, m, hm1, hm2⟩ := hA N
    obtain ⟨e1, e2⟩ := vn_div_eq hA1 h1 h2 hF hm1 hm2
    refine ⟨n, hn, hna, ?_, ?_⟩
    · rw [e1]
      exact noZeroDigit_floor h1 (by linarith) hF m
    · rw [e2 hPF]
      exact noZeroDigit_floor (by linarith) (by linarith) (fracZF_two_mul (by linarith) hF hPF) m

/-! ### Theorem 7.1 for `F` and `G` -/

/-- **Theorem 7.1:** `dim_H F = log₁₀ 9`. -/
theorem dimH_setF : dimH setF = ENNReal.ofReal (Real.logb 10 9) :=
  le_antisymm dimH_setF_le ((dimH_setFap_ge 0 1 le_rfl).trans (dimH_mono (setFap_subset 0 1)))

/-- **Theorem 7.1:** `dim_H G = log₁₀ b`, `b = (9 + √65)/2`. -/
theorem dimH_setG : dimH setG = ENNReal.ofReal (Real.logb 10 bG) :=
  le_antisymm dimH_setG_le ((dimH_setGap_ge 0 1 le_rfl).trans (dimH_mono (setGap_subset 0 1)))

/-- **Theorem 7.1, progressions:** the equality for `F` holds with `n` restricted to any
progression `n ≡ a (mod q)`. -/
theorem dimH_setFap (a q : ℕ) (hq : 1 ≤ q) :
    dimH (setFap a q) = ENNReal.ofReal (Real.logb 10 9) :=
  le_antisymm ((dimH_mono (setFap_subset a q)).trans dimH_setF_le) (dimH_setFap_ge a q hq)

/-- **Theorem 7.1, progressions:** the equality for `G` holds with `n` restricted to any
progression `n ≡ a (mod q)`. -/
theorem dimH_setGap (a q : ℕ) (hq : 1 ≤ q) :
    dimH (setGap a q) = ENNReal.ofReal (Real.logb 10 bG) :=
  le_antisymm ((dimH_mono (setGap_subset a q)).trans dimH_setG_le) (dimH_setGap_ge a q hq)

end ZeroFreePowers
