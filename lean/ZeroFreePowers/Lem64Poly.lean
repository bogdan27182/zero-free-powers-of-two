import ZeroFreePowers.Lem64Hyp

/-!
# Lemma 6.4, part B: `u (1 + w)^z` modulo `5^γ` as a polynomial in `z`

Let `w = 5^k w'` with `5 ∤ w'`, and `γ ≤ kD`. The binomial expansion
`(1 + w)^z = ∑_j C(z, j) w^j` stops modulo `5^γ` at `j < D`, and
`C(z, j) w^j = (w^j / j!) · z(z-1)⋯(z-j+1)` with `w^j / j!` a `5`-adic integer. This gives
`b_t ∈ ℤ/5^γ` with `u (1 + w)^z ≡ ∑_{t < D} b_t z^t` for all `z` (`poly_mod`), where `b_t` has
`5`-adic valuation exactly `k t - v₅(t!)` when that is below `γ` and the term `j = t` dominates
(`b_val`). The paper uses the `5`-adic logarithm; the binomial expansion gives the same
coefficients' valuations without `5`-adic analysis.
-/

namespace ZeroFreePowers

open Finset Polynomial

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `v₅(j!)`. -/
noncomputable def e5 (j : ℕ) : ℕ := padicValNat 5 j.factorial

lemma four_e5_le (j : ℕ) : 4 * e5 j ≤ j := by
  have := sub_one_mul_padicValNat_factorial (p := 5) j
  unfold e5
  omega

lemma pow_e5_dvd (j : ℕ) : 5 ^ e5 j ∣ j.factorial := pow_padicValNat_dvd

lemma coprime_mfac (j : ℕ) : Nat.Coprime (j.factorial / 5 ^ e5 j) 5 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
  intro h
  have h1 : 5 ^ (e5 j + 1) ∣ j.factorial := by
    rw [← Nat.mul_div_cancel' (pow_e5_dvd j), pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero j) h1

section poly

variable (k w' u γ D : ℕ)

/-- `w^j / 5^(v₅(j!))`. -/
noncomputable def Wj (j : ℕ) : ℕ := 5 ^ (k * j - e5 j) * w' ^ j

/-- The `5`-free part of `j!`. -/
noncomputable def mj (j : ℕ) : ℕ := j.factorial / 5 ^ e5 j

/-- The image of `w^j / j!` in `ℤ/5^γ`. -/
noncomputable def betaj (j : ℕ) : ZMod (5 ^ γ) := (Wj k w' j : ZMod (5 ^ γ)) * ((mj j : ℕ) : ZMod (5 ^ γ))⁻¹

/-- The coefficients of `z(z-1)⋯(z-j+1)`. -/
noncomputable def cjt (j t : ℕ) : ℤ := (descPochhammer ℤ j).coeff t

/-- The coefficient of `z^t`. -/
noncomputable def bt (t : ℕ) : ZMod (5 ^ γ) :=
  ∑ j ∈ range D, (u : ZMod (5 ^ γ)) * betaj k w' γ j * ((cjt j t : ℤ) : ZMod (5 ^ γ))

end poly

lemma mj_mul (j : ℕ) : 5 ^ e5 j * mj j = j.factorial := Nat.mul_div_cancel' (pow_e5_dvd j)

lemma mj_inv (γ j : ℕ) : ((mj j : ℕ) : ZMod (5 ^ γ)) * ((mj j : ℕ) : ZMod (5 ^ γ))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ ((coprime_mfac j).pow_right γ)

lemma w_pow_eq {k w' : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (5 ^ k * w') ^ j = 5 ^ e5 j * Wj k w' j := by
  unfold Wj
  have h4 := four_e5_le j
  have hle : e5 j ≤ k * j := by nlinarith
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

/-- `C(z, j) w^j = (w^j/j!) z(z-1)⋯(z-j+1)` in `ℤ/5^γ`. -/
lemma choose_term {k w' : ℕ} (hk : 1 ≤ k) (γ z j : ℕ) :
    (((5 ^ k * w') ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) =
      betaj k w' γ j * ((z.descFactorial j : ℕ) : ZMod (5 ^ γ)) := by
  have hnat : (5 ^ k * w') ^ j * z.choose j * mj j = Wj k w' j * z.descFactorial j := by
    rw [w_pow_eq hk, Nat.descFactorial_eq_factorial_mul_choose, ← mj_mul]
    ring
  have hz : (((5 ^ k * w') ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) * ((mj j : ℕ) : ZMod (5 ^ γ)) =
      (Wj k w' j : ZMod (5 ^ γ)) * ((z.descFactorial j : ℕ) : ZMod (5 ^ γ)) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod (5 ^ γ))) hnat
  unfold betaj
  calc (((5 ^ k * w') ^ j * z.choose j : ℕ) : ZMod (5 ^ γ))
      = (((5 ^ k * w') ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) * ((mj j : ℕ) : ZMod (5 ^ γ)) *
          ((mj j : ℕ) : ZMod (5 ^ γ))⁻¹ := by rw [mul_assoc, mj_inv, mul_one]
    _ = _ := by rw [hz]; ring

lemma descFactorial_eq_sum {γ D j : ℕ} (hj : j < D) (z : ℕ) :
    ((z.descFactorial j : ℕ) : ZMod (5 ^ γ)) =
      ∑ t ∈ range D, ((cjt j t : ℤ) : ZMod (5 ^ γ)) * (z : ZMod (5 ^ γ)) ^ t := by
  have h1 := descPochhammer_eval_eq_descFactorial ℤ z j
  have hdeg : (descPochhammer ℤ j).natDegree < D := by
    rw [descPochhammer_natDegree]
    exact hj
  rw [eval_eq_sum_range' hdeg] at h1
  have h2 := congrArg (fun n : ℤ => (n : ZMod (5 ^ γ))) h1
  push_cast at h2
  rw [← h2]
  rfl

/-- **The polynomial representation modulo `5^γ`.** -/
lemma poly_mod {k w' u γ D : ℕ} (hk : 1 ≤ k) (hD : γ ≤ k * D) (z : ℕ) :
    ((u * (1 + 5 ^ k * w') ^ z : ℕ) : ZMod (5 ^ γ)) =
      ∑ t ∈ range D, bt k w' u γ D t * (z : ZMod (5 ^ γ)) ^ t := by
  set w := 5 ^ k * w' with hw
  have hexp : (1 + w) ^ z = ∑ j ∈ range (z + 1 + D), w ^ j * z.choose j := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have htail : ∀ j, D ≤ j → ((w ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) = 0 := by
    intro j hj
    rw [ZMod.natCast_eq_zero_iff]
    apply Dvd.dvd.mul_right
    rw [hw, mul_pow, ← pow_mul]
    apply Dvd.dvd.mul_right
    exact Nat.pow_dvd_pow 5 (by nlinarith)
  have hsplit : ((∑ j ∈ range (z + 1 + D), w ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) =
      ∑ j ∈ range D, ((w ^ j * z.choose j : ℕ) : ZMod (5 ^ γ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show D ≤ z + 1 + D by omega)]
    push_cast
    rw [Finset.sum_eq_zero (s := Ico D (z + 1 + D)) (fun j hj => by
      have := htail j (Finset.mem_Ico.1 hj).1
      push_cast at this
      exact this), add_zero]
  rw [Nat.cast_mul, hexp, hsplit, Finset.mul_sum]
  unfold bt
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hw, choose_term hk, descFactorial_eq_sum (Finset.mem_range.1 hj), Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

lemma cjt_self (j : ℕ) : cjt j j = 1 := by
  unfold cjt
  have h := monic_descPochhammer ℤ j
  have hd := descPochhammer_natDegree ℤ j
  have := h.coeff_natDegree
  rwa [hd] at this

lemma cjt_eq_zero {j t : ℕ} (h : j < t) : cjt j t = 0 := by
  unfold cjt
  apply coeff_eq_zero_of_natDegree_lt
  rw [descPochhammer_natDegree]
  exact h

/-- **The valuation of `b_t`.** -/
lemma b_val {k w' u γ D t : ℕ} (hw' : Nat.Coprime w' 5) (hu : Nat.Coprime u 5)
    (htD : t < D) (hv : k * t - e5 t < γ)
    (hdom : ∀ j, t < j → j < D → k * t - e5 t + 1 ≤ k * j - e5 j) :
    ∃ a, Nat.Coprime a 5 ∧ (bt k w' u γ D t).val = 5 ^ (k * t - e5 t) * a := by
  set v := k * t - e5 t with hvdef
  set U : ZMod (5 ^ γ) := (u : ZMod (5 ^ γ)) * (w' : ZMod (5 ^ γ)) ^ t *
    ((mj t : ℕ) : ZMod (5 ^ γ))⁻¹ with hU
  set Y : ZMod (5 ^ γ) := ∑ j ∈ Ioo t D, (u : ZMod (5 ^ γ)) * (5 : ZMod (5 ^ γ)) ^ (k * j - e5 j - v - 1) *
    (w' : ZMod (5 ^ γ)) ^ j * ((mj j : ℕ) : ZMod (5 ^ γ))⁻¹ * ((cjt j t : ℤ) : ZMod (5 ^ γ)) with hY
  have hb : bt k w' u γ D t = (5 : ZMod (5 ^ γ)) ^ v * (U + 5 * Y) := by
    unfold bt
    have hsplit : range D = (range t ∪ {t}) ∪ Ioo t D := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hd1 : Disjoint (range t ∪ {t}) (Ioo t D) := Finset.disjoint_left.2 (fun j hj hj' => by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo] at hj hj'
      omega)
    have hd2 : Disjoint (range t) {t} := Finset.disjoint_left.2 (fun j hj hj' => by
      simp only [Finset.mem_range, Finset.mem_singleton] at hj hj'
      omega)
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    · rw [Finset.sum_eq_zero (s := range t) (fun j hj => by
        rw [cjt_eq_zero (Finset.mem_range.1 hj)]; simp), zero_add, Finset.sum_singleton, cjt_self]
      rw [mul_add, hU, hY, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · unfold betaj Wj
        push_cast
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ioo] at hj
        have hd := hdom j hj.1 hj.2
        obtain ⟨d, hd'⟩ : ∃ d, k * j - e5 j = v + 1 + d := ⟨k * j - e5 j - v - 1, by omega⟩
        unfold betaj Wj
        push_cast
        rw [hd', show v + 1 + d - v - 1 = d by omega, pow_add, pow_add]
        ring
  -- `U + 5Y` is not divisible by `5`
  set c := U + 5 * Y with hc
  have h5 : (5 : ℕ) ∣ 5 ^ γ := dvd_pow_self 5 (by omega)
  set φ := ZMod.castHom h5 (ZMod 5) with hφ
  have hφU : φ U ≠ 0 := by
    intro h0
    have hm := mj_inv γ t
    have h1 : φ (U * ((mj t : ℕ) : ZMod (5 ^ γ))) = φ ((u : ZMod (5 ^ γ)) * (w' : ZMod (5 ^ γ)) ^ t) := by
      congr 1
      rw [hU, mul_assoc, mul_assoc, mul_comm _ ((mj t : ℕ) : ZMod (5 ^ γ)), mj_inv, mul_one]
    rw [map_mul, h0, zero_mul, map_mul, map_pow, map_natCast, map_natCast] at h1
    have hu5 : (u : ZMod 5) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).1 hu.symm
    have hw5 : (w' : ZMod 5) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).1 hw'.symm
    exact mul_ne_zero hu5 (pow_ne_zero t hw5) h1.symm
  have hφc : φ c ≠ 0 := by
    rw [hc, map_add, map_mul φ (5 : ZMod (5 ^ γ)) Y]
    have : φ (5 : ZMod (5 ^ γ)) = 0 := by
      rw [show (5 : ZMod (5 ^ γ)) = ((5 : ℕ) : ZMod (5 ^ γ)) by norm_cast, map_natCast]
      exact ZMod.natCast_self 5
    rw [this, zero_mul, add_zero]
    exact hφU
  have hcval : ¬ 5 ∣ c.val := by
    intro hdiv
    apply hφc
    rw [hφ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hdiv
  -- the value
  have hlt : 5 ^ v < 5 ^ γ := Nat.pow_lt_pow_right (by norm_num) hv
  refine ⟨c.val % 5 ^ (γ - v), ?_, ?_⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
    intro hdiv
    apply hcval
    have h1 : 5 ∣ 5 ^ (γ - v) := dvd_pow_self 5 (by omega)
    have := Nat.div_add_mod c.val (5 ^ (γ - v))
    rw [← this]
    exact Dvd.dvd.add (Dvd.dvd.mul_right h1 _) hdiv
  · rw [hb, ZMod.val_mul, show (5 : ZMod (5 ^ γ)) ^ v = ((5 ^ v : ℕ) : ZMod (5 ^ γ)) by push_cast; ring,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have e : 5 ^ γ = 5 ^ v * 5 ^ (γ - v) := by rw [← pow_add]; congr 1; omega
    have key : ∀ x : ℕ, 5 ^ v * x % 5 ^ γ = 5 ^ v * (x % 5 ^ (γ - v)) := by
      intro x
      rw [e, Nat.mul_mod_mul_left]
    exact key c.val

end ZeroFreePowers
