import ZeroFreePowers.DigitSums

/-!
# Splitting sums over words into a low and a high block

* `zeroFreeWord_add_iff`: a `(w+m)`-digit word is zero-free exactly when its low `w` digits and
  its high `m` digits are.
* `sum_zfw_add`, `sum_range_ten_pow_add`: sums over zero-free words, or over all words, of
  length `w + m` as double sums over the two blocks.
* `Sw j`, the paper's `𝒮_j`: zero-free `j`-digit words divisible by `2^j`; `card_Sw` identifies
  its size with `E_j = f_j(0)`.
* `exists_kappa`: for `2^w ∣ a₁`, the high blocks `a₂` with `2^(w+m) ∣ a₁ + 10^w a₂` form one
  residue class modulo `2^m`.
* `sum_Sw_add`: sums over `𝒮_(w+m)` split into `a₁ ∈ 𝒮_w` and `a₂` in that class.
-/

namespace ZeroFreePowers

open Finset

lemma zeroFreeWord_add_iff {w m v : ℕ} :
    ZeroFreeWord (w + m) v ↔ ZeroFreeWord w (v % 10 ^ w) ∧ ZeroFreeWord m (v / 10 ^ w) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h.window (i := 0) (w := w) (by omega)
      simpa using this
    · have h1 := h.window (i := w) (w := m) le_rfl
      have hlt : v / 10 ^ w < 10 ^ m := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]
        exact h.1
      rwa [Nat.mod_eq_of_lt hlt] at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i hi => ?_⟩
    · have := h2.1
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm m] at this
      exact this
    · rcases lt_or_ge i w with hiw | hiw
      · rw [← digit_mod_pow hiw]
        exact h1.2 i hiw
      · have := h2.2 (i - w) (by omega)
        rwa [digit_div_pow, show w + (i - w) = i by omega] at this

/-- Sums over zero-free words of length `w + m`. -/
lemma sum_zfw_add {M : Type*} [AddCommMonoid M] (w m : ℕ) (f : ℕ → M) :
    ∑ v ∈ zfw (w + m), f v = ∑ v₁ ∈ zfw w, ∑ v₂ ∈ zfw m, f (v₁ + 10 ^ w * v₂) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 + 10 ^ w * p.2) (fun v => (v % 10 ^ w, v / 10 ^ w))
  · intro p hp
    simp only [Finset.mem_product, mem_zfw] at hp ⊢
    have hlt := hp.1.1
    rw [zeroFreeWord_add_iff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    exact hp
  · intro v hv
    simp only [Finset.mem_product, mem_zfw] at hv ⊢
    exact zeroFreeWord_add_iff.1 hv
  · intro p hp
    simp only [Finset.mem_product, mem_zfw] at hp
    have hlt := hp.1.1
    ext
    · show (p.1 + 10 ^ w * p.2) % 10 ^ w = p.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · show (p.1 + 10 ^ w * p.2) / 10 ^ w = p.2
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · intro v _
    exact Nat.mod_add_div v (10 ^ w)
  · intro p _
    rfl

/-- Sums over all words of length `w + m`. -/
lemma sum_range_ten_pow_add {M : Type*} [AddCommMonoid M] (w m : ℕ) (f : ℕ → M) :
    ∑ z ∈ range (10 ^ (w + m)), f z =
      ∑ z₁ ∈ range (10 ^ w), ∑ z₂ ∈ range (10 ^ m), f (z₁ + 10 ^ w * z₂) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 + 10 ^ w * p.2) (fun v => (v % 10 ^ w, v / 10 ^ w))
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    have h1 : 10 ^ w * p.2 + 10 ^ w ≤ 10 ^ w * 10 ^ m := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp.2
    rw [pow_add]
    omega
  · intro v hv
    simp only [Finset.mem_product, Finset.mem_range] at hv ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm m]
    exact hv
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    ext
    · show (p.1 + 10 ^ w * p.2) % 10 ^ w = p.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · show (p.1 + 10 ^ w * p.2) / 10 ^ w = p.2
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp.1, zero_add]
  · intro v _
    exact Nat.mod_add_div v (10 ^ w)
  · intro p _
    rfl

/-- The paper's `𝒮_j`: zero-free `j`-digit words divisible by `2^j`. -/
def Sw (j : ℕ) : Finset ℕ := (zfw j).filter (fun a => 2 ^ j ∣ a)

lemma mem_Sw {j a : ℕ} : a ∈ Sw j ↔ ZeroFreeWord j a ∧ 2 ^ j ∣ a := by
  unfold Sw
  rw [Finset.mem_filter, mem_zfw]

/-- `|𝒮_j| = E_j = f_j(0)`. -/
lemma card_Sw (j : ℕ) : (Sw j).card = fib j 0 := by
  unfold Sw zfw fib
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Int.modEq_zero_iff_dvd, show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by push_cast; rfl,
    Int.natCast_dvd_natCast]

/-- For `2^w ∣ a₁`, the condition `2^(w+m) ∣ a₁ + 10^w a₂` fixes `a₂` modulo `2^m`. -/
lemma exists_kappa (w m a₁ : ℕ) (ha : 2 ^ w ∣ a₁) :
    ∃ κ : ℤ, ∀ a₂ : ℕ, 2 ^ (w + m) ∣ a₁ + 10 ^ w * a₂ ↔ (a₂ : ℤ) ≡ κ [ZMOD 2 ^ m] := by
  obtain ⟨A, rfl⟩ := ha
  have hc : IsCoprime ((5 : ℤ) ^ w) (2 ^ m) :=
    IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  obtain ⟨x, y, hxy⟩ := hc
  refine ⟨-(A * x), fun a₂ => ?_⟩
  rw [Int.modEq_iff_dvd]
  have key : 2 ^ (w + m) ∣ 2 ^ w * A + 10 ^ w * a₂ ↔ 2 ^ m ∣ A + 5 ^ w * a₂ := by
    rw [show 2 ^ w * A + 10 ^ w * a₂ = 2 ^ w * (A + 5 ^ w * a₂) by
      rw [show (10 : ℕ) ^ w = 2 ^ w * 5 ^ w by rw [← mul_pow]; norm_num]; ring, pow_add]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
  rw [key, ← Int.natCast_dvd_natCast]
  push_cast
  -- `2^m ∣ A + 5^w a₂ ↔ 2^m ∣ -(A x) - a₂`, using `x 5^w + y 2^m = 1`
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-(x * q) - y * a₂, ?_⟩
    linear_combination (-x) * hq + (a₂ : ℤ) * hxy
  · rintro ⟨q, hq⟩
    refine ⟨-(5 ^ w * q) + y * A, ?_⟩
    linear_combination (-(5 : ℤ) ^ w) * hq - (A : ℤ) * hxy

/-- The class `κ(a₁)` of the high blocks over `a₁`. -/
noncomputable def kappa (w m a₁ : ℕ) : ℤ :=
  if h : 2 ^ w ∣ a₁ then Classical.choose (exists_kappa w m a₁ h) else 0

lemma kappa_spec {w m a₁ : ℕ} (ha : 2 ^ w ∣ a₁) (a₂ : ℕ) :
    2 ^ (w + m) ∣ a₁ + 10 ^ w * a₂ ↔ (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m] := by
  unfold kappa
  rw [dif_pos ha]
  exact Classical.choose_spec (exists_kappa w m a₁ ha) a₂

/-- Sums over `𝒮_(w+m)` by the low block `a₁ ∈ 𝒮_w` and the high block `a₂`. -/
lemma sum_Sw_add {M : Type*} [AddCommMonoid M] (w m : ℕ) (f : ℕ → M) :
    ∑ a ∈ Sw (w + m), f a = ∑ a₁ ∈ Sw w, ∑ a₂ ∈ (zfw m).filter
      (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]), f (a₁ + 10 ^ w * a₂) := by
  classical
  unfold Sw
  rw [Finset.sum_filter, sum_zfw_add, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a₁ ha₁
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

/-- The number of high blocks over a fixed low block is at most `max_v f_m(v)`. -/
lemma card_high_le {w m a₁ F : ℕ} (hF : ∀ v : ℤ, fib m v ≤ F) :
    ((zfw m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m])).card ≤ F := by
  refine le_trans (le_of_eq ?_) (hF (kappa w m a₁))
  unfold zfw fib
  rw [Finset.filter_filter]

end ZeroFreePowers
