import ZeroFreePowers.Discrepancy
import ZeroFreePowers.CountProgression

/-!
# Theorems 1.1 and 1.2

`Zcount q a X` counts the `t < X` for which `q · 2^(a+t)` has no decimal zero.

* `Zcount_le_Tcount`: for `n ≥ 4j`, a zero-free `q 2^n` has a zero-free ending of `j` digits,
  which is also the ending of `2^(n+h)` with `2^h ≡ q (mod 5^j)`. Hence
  `Z ≤ 4j + T_j(I')` for an interval `I'` of length `X` (inequality (2.1) of the paper, and the
  reduction of Theorem 1.2 to Theorem 1.1).
* `Zcount_le_explicit`: with Proposition 2.7, for `j = 2s` and `X ≤ 5^ℓ`,
  `Z ≤ 8s + 2·10^11 X α^(2s) + K (1+2s)^5 (5η)^s g^(2s-1-ℓ)`.
* `theorem_1_1_of_certs`: choosing `j ≈ (51/37) log₅ X` gives `Z ≤ C X^0.90977`, under
  Certificates 2–4.
-/

namespace ZeroFreePowers

open Finset

/-- `Z_q(a, X)`: the number of `t < X` with `q · 2^(a+t)` zero-free. -/
def Zcount (q a X : ℕ) : ℕ := ((range X).filter (fun t => NoZeroDigit (q * 2 ^ (a + t)))).card

lemma Zcount_le (q a X : ℕ) : Zcount q a X ≤ X := by
  unfold Zcount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma mod_mem_Sw {x j : ℕ} (hx : NoZeroDigit x) (hlen : 10 ^ j ≤ x) (h2 : 2 ^ j ∣ x) :
    x % 10 ^ j ∈ Sw j := by
  rw [mem_Sw]
  refine ⟨?_, (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) j)).2 h2⟩
  have := zeroFreeWord_block (v := 0) (m := j) hx (by simpa using hlen)
  simpa [block] using this

/-- **Inequality (2.1) and the reduction of Theorem 1.2.** -/
theorem Zcount_le_Tcount {q a X j : ℕ} (hj : 1 ≤ j) (hq : 1 ≤ q) :
    ∃ A, j ≤ A ∧ Zcount q a X ≤ 4 * j + Tcount j A X := by
  classical
  by_cases h5q : 5 ∣ q
  · -- a units zero at every positive exponent
    refine ⟨j, le_rfl, ?_⟩
    have : Zcount q a X ≤ 1 := by
      unfold Zcount
      have hsub : (range X).filter (fun t => NoZeroDigit (q * 2 ^ (a + t))) ⊆
          (range X).filter (fun t => a + t = 0) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        refine ⟨ht.1, ?_⟩
        by_contra hne
        obtain ⟨e, he⟩ : ∃ e, a + t = e + 1 := ⟨a + t - 1, by omega⟩
        have h10 : 10 ∣ q * 2 ^ (a + t) := by
          obtain ⟨r, hr⟩ := h5q
          rw [hr, he, pow_succ]
          exact ⟨r * 2 ^ e, by ring⟩
        have hd0 : digit (q * 2 ^ (a + t)) 0 = 0 := by rw [digit_zero]; omega
        have hge : 10 ^ (0 + 1) ≤ q * 2 ^ (a + t) := by
          have := Nat.le_of_dvd (by positivity) h10
          simpa using this
        exact not_noZeroDigit_of_digit hd0 hge ht.2
      refine (Finset.card_le_card hsub).trans ?_
      apply Finset.card_le_one.2
      intro t ht t' ht'
      simp only [Finset.mem_filter] at ht ht'
      omega
    omega
  -- the exponent shift `h` with `2^h ≡ q (mod 5^j)`
  obtain ⟨h, hh⟩ := exists_two_pow_modEq_five hj h5q
  set B := max a (4 * j) with hB
  refine ⟨B + h, by omega, ?_⟩
  unfold Zcount Tcount
  rw [← Finset.card_filter_add_card_filter_not (s := (range X).filter (fun t => NoZeroDigit (q * 2 ^ (a + t)))) (fun t => a + t < 4 * j)]
  apply add_le_add
  · -- small exponents
    refine (Finset.card_le_card (t := range (4 * j)) ?_).trans (by simp)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    omega
  · -- the shift `t ↦ a + t - B`
    apply Finset.card_le_card_of_injOn (fun t => a + t - B)
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
      obtain ⟨⟨htX, hz⟩, hbig⟩ := ht
      refine ⟨by omega, ?_⟩
      have hexp : B + h + (a + t - B) = a + t + h := by omega
      rw [hexp]
      have hlen : 10 ^ j ≤ q * 2 ^ (a + t) :=
        (ten_pow_le_two_pow (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
      have hmem := mod_mem_Sw hz hlen (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) q)
      have heq : 2 ^ (a + t + h) % 10 ^ j = q * 2 ^ (a + t) % 10 ^ j := by
        change 2 ^ (a + t + h) ≡ q * 2 ^ (a + t) [MOD 10 ^ j]
        rw [show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; norm_num,
          ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow j j (by norm_num))]
        constructor
        · exact (Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (by omega))).trans
            (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) q)).symm
        · rw [pow_add, mul_comm]
          exact hh.mul_right _
      rw [heq]
      exact hmem
    · intro t ht t' ht' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ht'
      simp only at heq
      omega

/-! ### The explicit bound -/

/-- **The explicit bound**, under Certificates 2–4. -/
theorem Zcount_le_explicit {C η Cρ ρ h₀ : ℝ} (hA : CertAffine C η) (hR : CertRho Cρ ρ)
    (hH : CertH0 h₀) (hC1 : 1 ≤ C) (hC8 : C ≤ 8) (hη : 1 ≤ η) (hρ : 0 < ρ) (hCρ : 0 ≤ Cρ)
    (hh0 : 0 ≤ h₀) (hh0ρ : h₀ ≤ ρ) (hg1 : lam * ρ ≤ 5 * η) (hlr : lam ≤ 5 * ρ)
    {q a X s ℓ : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hℓ1 : s - 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * s - 1)
    (hX : (X : ℝ) ≤ 5 ^ ℓ) :
    (Zcount q a X : ℝ) ≤ 8 * s + 2 * 10 ^ 11 * X * (lam / 5) ^ (2 * s) +
      (1280 * 10 ^ 22 * Cρ + 2 * 10 ^ 11) * (1 + 2 * s) ^ 5 * (5 * η) ^ s *
        (lam * ρ / (5 * η)) ^ (2 * s - 1 - ℓ) := by
  obtain ⟨A, hA', hZ⟩ := Zcount_le_Tcount (q := q) (a := a) (X := X) (j := 2 * s) (by omega) hq
  have hT := Tcount_le (L := X) (by omega : 1 ≤ 2 * s) hA'
  have herr := error_le hA hR hH hC1 hC8 hη hρ hCρ hh0 hh0ρ hg1 hlr (A := A) (L := X)
    hs hℓ1 hℓ2 le_rfl hX (by positivity)
  have hlam := lam_pos
  -- the main term
  have hmain : (X : ℝ) * fib (2 * s) 0 / period (2 * s) ≤ 2 * 10 ^ 11 * X * (lam / 5) ^ (2 * s) := by
    have hE := fib_le (2 * s) 0
    have hP : (period (2 * s) : ℝ) = 4 / 5 * 5 ^ (2 * s) := by
      rw [period_two_mul_eq]
      push_cast
      rw [show (5 : ℝ) ^ (2 * s) = 5 * 5 ^ (2 * s - 1) by
        rw [← pow_succ']; congr 1; omega]
      ring
    rw [hP, div_pow]
    have hX0 : (0 : ℝ) ≤ X := by positivity
    have h5 : (0 : ℝ) < 5 ^ (2 * s) := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc (X : ℝ) * fib (2 * s) 0 ≤ X * (10 ^ 11 * lam ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hE hX0
      _ ≤ 2 * 10 ^ 11 * X * (lam ^ (2 * s) / 5 ^ (2 * s)) * (4 / 5 * 5 ^ (2 * s)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          field_simp
          nlinarith [pow_pos hlam (2 * s)]
  have hZ' : (Zcount q a X : ℝ) ≤ 4 * (2 * s : ℕ) + Tcount (2 * s) A X := by exact_mod_cast hZ
  push_cast at hZ'
  linarith

/-! ### The exponent `0.90977` -/

/-- `θ₁`: `α^5100000 · 5^333851 ≤ 1` with `α = λ/5 = 12279378/13643749`. -/
theorem theta1_check : 12279378 ^ 5100000 * 5 ^ 333851 ≤ 13643749 ^ 5100000 := by decide +kernel

/-- `θ₂ ≤ 0.90976`: `(5η)^5100000 g^2800000 ≤ 5^6732224` with `5η = 8489/1000` and
`g = λρ/(5η) = 112829064753/115821785261`. -/
theorem theta2_check : 8489 ^ 5100000 * 112829064753 ^ 2800000 ≤
    5 ^ 6732224 * (1000 ^ 5100000 * 115821785261 ^ 2800000) := by decide +kernel

/-- The constants of the paper. -/
noncomputable def ηc : ℝ := 16978 / 10000
noncomputable def ρc : ℝ := 18377 / 10000
noncomputable def gc : ℝ := lam * ρc / (5 * ηc)

lemma lam_div_five : lam / 5 = 12279378 / 13643749 := by unfold lam; norm_num
lemma five_ηc : 5 * ηc = 8489 / 1000 := by unfold ηc; norm_num
lemma gc_eq : gc = 112829064753 / 115821785261 := by unfold gc lam ρc ηc; norm_num

lemma le_rpow_of_pow_le' {a e : ℝ} {N : ℕ} (hN : N ≠ 0)
    (h : a ^ N ≤ (5 : ℝ) ^ (e * N)) : a ≤ (5 : ℝ) ^ e := by
  have h5 : ((5 : ℝ) ^ e) ^ N = (5 : ℝ) ^ (e * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact le_of_pow_le_pow_left₀ hN (by positivity) (h.trans_eq h5.symm)

/-- `α^(51/37) ≤ 5^(-0.09023)`. -/
lemma alpha_rpow_le : (lam / 5) ^ ((51 : ℝ) / 37) ≤ (5 : ℝ) ^ (-(9023 : ℝ) / 100000) := by
  have hα : 0 < lam / 5 := by have := lam_pos; positivity
  apply le_rpow_of_pow_le' (N := 3700000) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
    show (51 : ℝ) / 37 * ((3700000 : ℕ) : ℝ) = ((5100000 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast,
    show -(9023 : ℝ) / 100000 * ((3700000 : ℕ) : ℝ) = -((333851 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, lam_div_five, div_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast theta1_check

/-- `(5η)^(51/74) g^(14/37) ≤ 5^0.90976`. -/
lemma theta2_rpow_le :
    (5 * ηc) ^ ((51 : ℝ) / 74) * gc ^ ((14 : ℝ) / 37) ≤ (5 : ℝ) ^ ((90976 : ℝ) / 100000) := by
  have h5η : 0 < 5 * ηc := by rw [five_ηc]; norm_num
  have hg : 0 < gc := by rw [gc_eq]; norm_num
  apply le_rpow_of_pow_le' (N := 7400000) (by norm_num)
  rw [mul_pow, ← Real.rpow_natCast ((5 * ηc) ^ _), ← Real.rpow_mul h5η.le,
    ← Real.rpow_natCast (gc ^ _), ← Real.rpow_mul hg.le,
    show (51 : ℝ) / 74 * ((7400000 : ℕ) : ℝ) = ((5100000 : ℕ) : ℝ) by push_cast; norm_num,
    show (14 : ℝ) / 37 * ((7400000 : ℕ) : ℝ) = ((2800000 : ℕ) : ℝ) by push_cast; norm_num,
    show (90976 : ℝ) / 100000 * ((7400000 : ℕ) : ℝ) = ((6732224 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, five_ηc, gc_eq, div_pow, div_pow,
    div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact_mod_cast theta2_check

/-- `a^L ≤ X^e` when `a ≤ 5^e`, `0 ≤ L` and `5^L = X`. -/
lemma rpow_le_of_le_five_rpow {a e L X : ℝ} (ha : 0 ≤ a) (h : a ≤ (5 : ℝ) ^ e) (hL : 0 ≤ L)
    (hX : (5 : ℝ) ^ L = X) : a ^ L ≤ X ^ e := by
  calc a ^ L ≤ ((5 : ℝ) ^ e) ^ L := Real.rpow_le_rpow ha h hL
    _ = X ^ e := by rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), hX]

lemma log_five_ge_one : 1 ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- `log₅ X ≤ X^ε/ε` for `X ≥ 0`, `ε > 0`. -/
lemma logb_le_rpow_div {X ε : ℝ} (hX : 0 ≤ X) (hε : 0 < ε) : Real.logb 5 X ≤ X ^ ε / ε := by
  rw [Real.logb]
  have h1 := Real.log_le_rpow_div hX hε
  have h0 : 0 ≤ X ^ ε / ε := by positivity
  rcases le_or_gt (Real.log X) 0 with hneg | hpos
  · exact (div_nonpos_of_nonpos_of_nonneg hneg (by linarith [log_five_ge_one])).trans h0
  · calc Real.log X / Real.log 5 ≤ Real.log X / 1 :=
          div_le_div_of_nonneg_left hpos.le (by norm_num) log_five_ge_one
      _ ≤ X ^ ε / ε := by rw [div_one]; exact h1

set_option maxHeartbeats 4000000 in
/-- **From the explicit bound to `X^0.90977`.** -/
theorem Zcount_le_rpow_of_explicit {K : ℝ} (hK : 0 ≤ K)
    (hexp : ∀ q a X s ℓ : ℕ, 1 ≤ q → 1 ≤ s → s - 1 ≤ ℓ → ℓ ≤ 2 * s - 1 → (X : ℝ) ≤ 5 ^ ℓ →
      (Zcount q a X : ℝ) ≤ 8 * s + 2 * 10 ^ 11 * X * (lam / 5) ^ (2 * s) +
        K * (1 + 2 * s) ^ 5 * (5 * ηc) ^ s * gc ^ (2 * s - 1 - ℓ)) :
    ∃ C : ℝ, ∀ q a X : ℕ, 1 ≤ q → (Zcount q a X : ℝ) ≤ C * (X : ℝ) ^ (0.90977 : ℝ) := by
  have hlam := lam_pos
  set α := lam / 5 with hαdef
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hαdef, lam_div_five]; norm_num
  have h5η : 1 ≤ 5 * ηc := by rw [five_ηc]; norm_num
  have hg0 : 0 < gc := by rw [gc_eq]; norm_num
  have hg1 : gc ≤ 1 := by rw [gc_eq]; norm_num
  set Cα := ((α ^ 2)⁻¹ : ℝ) with hCα
  set Cg := ((gc ^ 4)⁻¹ : ℝ) with hCg
  set Cp := ((1 + 10 ^ 6 : ℝ) ^ 5) with hCp
  refine ⟨5 ^ 11 + 9 + 2 * 10 ^ 11 * Cα + K * Cp * Cg, fun q a X hq => ?_⟩
  have hCpos : 0 ≤ 2 * 10 ^ 11 * Cα + K * Cp * Cg := by positivity
  rcases Nat.eq_zero_or_pos X with rfl | hX0
  · simp [Zcount, Real.zero_rpow (by norm_num : (0.90977 : ℝ) ≠ 0)]
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX0
  have hXe : (1 : ℝ) ≤ (X : ℝ) ^ (0.90977 : ℝ) := Real.one_le_rpow hXr (by norm_num)
  rcases lt_or_ge X (5 ^ 11) with hsmall | hlarge
  · have h1 : (Zcount q a X : ℝ) ≤ X := by exact_mod_cast Zcount_le q a X
    have h2 : (X : ℝ) ≤ 5 ^ 11 := by exact_mod_cast hsmall.le
    calc (Zcount q a X : ℝ) ≤ 5 ^ 11 := h1.trans h2
      _ ≤ 5 ^ 11 * (X : ℝ) ^ (0.90977 : ℝ) := le_mul_of_one_le_right (by norm_num) hXe
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
  -- the large range: `L = log₅ X ≥ 11`
  set Xr : ℝ := (X : ℝ) with hXrdef
  have hXpos : 0 < Xr := by linarith
  set L := Real.logb 5 Xr with hL
  have h5L : (5 : ℝ) ^ L = Xr := Real.rpow_logb (by norm_num) (by norm_num) hXpos
  have hL11 : 11 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    have : (5 : ℝ) ^ 11 ≤ Xr := by rw [hXrdef]; exact_mod_cast hlarge
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact this
  set s := ⌊(51 / 74 : ℝ) * L⌋₊ with hs
  set ℓ := ⌈L⌉₊ with hℓ
  have hs1 : (s : ℝ) ≤ 51 / 74 * L := Nat.floor_le (by positivity)
  have hs2 : 51 / 74 * L < s + 1 := Nat.lt_floor_add_one _
  have hℓ1' : L ≤ ℓ := Nat.le_ceil L
  have hℓ2' : (ℓ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs_ge : 1 ≤ s := by
    have : (1 : ℝ) < s + 1 := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ s by
      have h7 : (7 : ℝ) < 51 / 74 * L := by linarith
      have : (7 : ℝ) < s + 1 := by linarith
      have : (6 : ℝ) < s := by linarith
      linarith)
  have hcond1 : s - 1 ≤ ℓ := by
    have : (s : ℝ) ≤ ℓ := by linarith
    have : s ≤ ℓ := by exact_mod_cast this
    omega
  have hcond2 : ℓ ≤ 2 * s - 1 := by
    have h1 : (ℓ : ℝ) + 1 < 2 * s := by linarith
    have h2 : ℓ + 1 < 2 * s := by exact_mod_cast h1
    omega
  have hX5 : Xr ≤ 5 ^ ℓ := by
    rw [← h5L, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ1'
  have hbound := hexp q a X s ℓ hq hs_ge hcond1 hcond2 hX5
  -- term 1
  have hT1 : 8 * (s : ℝ) ≤ 9 * Xr ^ (0.90977 : ℝ) := by
    have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 0.90977) (by norm_num)
    have h2 : (s : ℝ) ≤ L := by linarith
    have h3 : 0 ≤ Xr ^ (0.90977 : ℝ) := by positivity
    rw [← hL] at h1
    calc 8 * (s : ℝ) ≤ 8 * (Xr ^ (0.90977 : ℝ) / 0.90977) := by linarith
      _ ≤ 9 * Xr ^ (0.90977 : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
          nlinarith
  -- term 2
  have hT2 : 2 * 10 ^ 11 * Xr * α ^ (2 * s) ≤ 2 * 10 ^ 11 * Cα * Xr ^ (0.90977 : ℝ) := by
    have e1 : α ^ (2 * s) ≤ α ^ ((51 : ℝ) / 37 * L - 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hα0 hα1
      push_cast; linarith
    have e2 : α ^ ((51 : ℝ) / 37 * L - 2) = Cα * (α ^ ((51 : ℝ) / 37)) ^ L := by
      rw [Real.rpow_sub hα0, ← Real.rpow_mul hα0.le, hCα,
        show (α : ℝ) ^ (2 : ℝ) = α ^ (2 : ℕ) by norm_cast]
      field_simp
    have e3 : (α ^ ((51 : ℝ) / 37)) ^ L ≤ Xr ^ (-(9023 : ℝ) / 100000) :=
      rpow_le_of_le_five_rpow (by positivity) alpha_rpow_le (by linarith) h5L
    have e4 : Xr * Xr ^ (-(9023 : ℝ) / 100000) = Xr ^ (0.90977 : ℝ) := by
      rw [← Real.rpow_one_add' hXpos.le (by norm_num)]
      norm_num
    calc 2 * 10 ^ 11 * Xr * α ^ (2 * s)
        ≤ 2 * 10 ^ 11 * Xr * (Cα * Xr ^ (-(9023 : ℝ) / 100000)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc α ^ (2 * s) ≤ α ^ ((51 : ℝ) / 37 * L - 2) := e1
            _ = Cα * (α ^ ((51 : ℝ) / 37)) ^ L := e2
            _ ≤ Cα * Xr ^ (-(9023 : ℝ) / 100000) :=
                mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 2 * 10 ^ 11 * Cα * (Xr * Xr ^ (-(9023 : ℝ) / 100000)) := by ring
      _ = _ := by rw [e4]
  -- term 3
  have hT3 : K * (1 + 2 * (s : ℝ)) ^ 5 * (5 * ηc) ^ s * gc ^ (2 * s - 1 - ℓ) ≤
      K * Cp * Cg * Xr ^ (0.90977 : ℝ) := by
    -- the polynomial factor
    have hp : (1 + 2 * (s : ℝ)) ^ 5 ≤ Cp * Xr ^ ((1 : ℝ) / 100000) := by
      have h1 := logb_le_rpow_div (X := Xr) hXpos.le (ε := 1 / 500000) (by norm_num)
      rw [← hL] at h1
      have hXε : 1 ≤ Xr ^ ((1 : ℝ) / 500000) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : 1 + 2 * (s : ℝ) ≤ (1 + 10 ^ 6) * Xr ^ ((1 : ℝ) / 500000) := by
        have : (s : ℝ) ≤ L := by linarith
        have h3 : 2 * L ≤ 10 ^ 6 * Xr ^ ((1 : ℝ) / 500000) := by
          rw [div_div_eq_mul_div, div_one] at h1
          linarith
        nlinarith
      calc (1 + 2 * (s : ℝ)) ^ 5 ≤ ((1 + 10 ^ 6) * Xr ^ ((1 : ℝ) / 500000)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h2 5
        _ = Cp * Xr ^ ((1 : ℝ) / 100000) := by
            rw [mul_pow, hCp, ← Real.rpow_natCast (Xr ^ _), ← Real.rpow_mul hXpos.le]
            norm_num
    -- the exponential factors
    have hfa : (5 * ηc) ^ s ≤ ((5 * ηc) ^ ((51 : ℝ) / 74)) ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le h5η (by linarith)
    have hcast : ((2 * s - 1 - ℓ : ℕ) : ℝ) = 2 * s - 1 - ℓ := by
      have hm : (2 * s - 1 - ℓ) + ℓ + 1 = 2 * s := by omega
      have : ((2 * s - 1 - ℓ : ℕ) : ℝ) + ℓ + 1 = 2 * s := by exact_mod_cast hm
      linarith
    have hfb : gc ^ (2 * s - 1 - ℓ) ≤ Cg * (gc ^ ((14 : ℝ) / 37)) ^ L := by
      rw [← Real.rpow_natCast, hcast]
      calc gc ^ (2 * (s : ℝ) - 1 - ℓ) ≤ gc ^ ((14 : ℝ) / 37 * L - 4) := by
            apply Real.rpow_le_rpow_of_exponent_ge hg0 hg1
            linarith
        _ = Cg * (gc ^ ((14 : ℝ) / 37)) ^ L := by
            rw [Real.rpow_sub hg0, ← Real.rpow_mul hg0.le, hCg,
              show (gc : ℝ) ^ (4 : ℝ) = gc ^ (4 : ℕ) by norm_cast]
            field_simp
    have hfc : ((5 * ηc) ^ ((51 : ℝ) / 74)) ^ L * (gc ^ ((14 : ℝ) / 37)) ^ L ≤
        Xr ^ ((90976 : ℝ) / 100000) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact rpow_le_of_le_five_rpow (by positivity) theta2_rpow_le (by linarith) h5L
    have hexpo : Xr ^ ((1 : ℝ) / 100000) * Xr ^ ((90976 : ℝ) / 100000) = Xr ^ (0.90977 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc K * (1 + 2 * (s : ℝ)) ^ 5 * (5 * ηc) ^ s * gc ^ (2 * s - 1 - ℓ)
        ≤ K * (Cp * Xr ^ ((1 : ℝ) / 100000)) * ((5 * ηc) ^ ((51 : ℝ) / 74)) ^ L *
            (Cg * (gc ^ ((14 : ℝ) / 37)) ^ L) := by
          apply mul_le_mul _ hfb (by positivity) (by positivity)
          apply mul_le_mul _ hfa (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hp hK
      _ = K * Cp * Cg * Xr ^ ((1 : ℝ) / 100000) *
            (((5 * ηc) ^ ((51 : ℝ) / 74)) ^ L * (gc ^ ((14 : ℝ) / 37)) ^ L) := by ring
      _ ≤ K * Cp * Cg * Xr ^ ((1 : ℝ) / 100000) * Xr ^ ((90976 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left hfc (by positivity)
      _ = K * Cp * Cg * Xr ^ (0.90977 : ℝ) := by rw [mul_assoc, hexpo]
  rw [← hXrdef] at hbound
  have hXe' : 1 ≤ Xr ^ (0.90977 : ℝ) := hXe
  calc (Zcount q a X : ℝ) ≤ 8 * s + 2 * 10 ^ 11 * Xr * α ^ (2 * s) +
        K * (1 + 2 * s) ^ 5 * (5 * ηc) ^ s * gc ^ (2 * s - 1 - ℓ) := hbound
    _ ≤ 9 * Xr ^ (0.90977 : ℝ) + 2 * 10 ^ 11 * Cα * Xr ^ (0.90977 : ℝ) +
        K * Cp * Cg * Xr ^ (0.90977 : ℝ) := by linarith
    _ ≤ (5 ^ 11 + 9 + 2 * 10 ^ 11 * Cα + K * Cp * Cg) * Xr ^ (0.90977 : ℝ) := by
        nlinarith

/-! ### Theorems 1.1 and 1.2, from Certificates 2–4 -/

/-- **Theorems 1.1 and 1.2 from the certificates.** Under Certificates 2–4 with the constants
of the paper (`C_F = 4.602`, `η = 1.6978`, `ρ = 1.8377`, `h₀ = 1.05`), there is an absolute
constant `C` such that for every integer `q ≥ 1` and every interval of `X` consecutive exponents,
at most `C X^0.90977` of the integers `q 2^n` have no decimal zero. -/
theorem theorem_1_2_of_certs (hA : CertAffine (4602 / 1000) ηc)
    (hR : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ CertRho Cρ ρc) (hH : CertH0 (105 / 100)) :
    ∃ C : ℝ, ∀ q a X : ℕ, 1 ≤ q → (Zcount q a X : ℝ) ≤ C * (X : ℝ) ^ (0.90977 : ℝ) := by
  obtain ⟨Cρ, hCρ, hR⟩ := hR
  have hlam : lam = 61396890 / 13643749 := rfl
  have hηc : ηc = 16978 / 10000 := rfl
  have hρc : ρc = 18377 / 10000 := rfl
  apply Zcount_le_rpow_of_explicit (K := 1280 * 10 ^ 22 * Cρ + 2 * 10 ^ 11) (by positivity)
  intro q a X s ℓ hq hs hℓ1 hℓ2 hX
  have := Zcount_le_explicit hA hR hH (by norm_num) (by norm_num) (by rw [hηc]; norm_num)
    (by rw [hρc]; norm_num) hCρ (by norm_num) (by rw [hρc]; norm_num)
    (by rw [hlam, hρc, hηc]; norm_num) (by rw [hlam, hρc]; norm_num)
    (a := a) hq hs hℓ1 hℓ2 hX
  simpa [gc] using this

/-- **Theorem 1.1 from the certificates.** -/
theorem theorem_1_1_of_certs (hA : CertAffine (4602 / 1000) ηc)
    (hR : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ CertRho Cρ ρc) (hH : CertH0 (105 / 100)) :
    ∃ C : ℝ, ∀ a X : ℕ,
      (((range X).filter (fun t => NoZeroDigit (2 ^ (a + t)))).card : ℝ) ≤
        C * (X : ℝ) ^ (0.90977 : ℝ) := by
  obtain ⟨C, hC⟩ := theorem_1_2_of_certs hA hR hH
  refine ⟨C, fun a X => ?_⟩
  have := hC 1 a X le_rfl
  simpa [Zcount] using this

end ZeroFreePowers
