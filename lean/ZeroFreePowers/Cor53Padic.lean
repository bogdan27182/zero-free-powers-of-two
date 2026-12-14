import ZeroFreePowers.Cor52
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Polynomial.Basic

/-!
# Corollary 5.3: a 5-adic point with zero-free stable endings

For `P ∈ ℤ[X]` and `x ∈ ℤ₅`, the stable ending of width `j` of `2^(4P(x) + r)` depends on
`P(x) mod 5^(j-1)`. If no fixed number of trailing digits forces a zero in `2^(4P(a) + r)`, the
sets of `x` whose stable endings of width `j` are zero-free are closed, nonempty and nested, so by
compactness of `ℤ₅` some `x₀` has all of them zero-free (`exists_good_point`). At a critical
point `P(x₀)` would be an ordinary integer `m`, and the ending of `2^(4m + r)` has a zero, so
`P'(x₀) ≠ 0`.
-/

namespace ZeroFreePowers

open Polynomial

/-! ### Stable endings -/

/-- The stable exponent of width `j` for the class of `w` modulo `5^(j-1)`. -/
def sexp (j w r : ℕ) : ℕ := 4 * (w % 5 ^ (j - 1)) + 4 * 5 ^ (j - 1) * j + r

/-- The stable ending of width `j` is zero-free. -/
def StableZF (j w r : ℕ) : Prop := ZeroFreeWord j (2 ^ sexp j w r % 10 ^ j)

lemma sexp_ge (j w r : ℕ) : j ≤ sexp j w r := by
  unfold sexp
  have : j ≤ 4 * 5 ^ (j - 1) * j := Nat.le_mul_of_pos_left j (by positivity)
  omega

lemma ending_eq_sexp {j u w r : ℕ} (hj : 1 ≤ j) (hu : u ≡ w [MOD 5 ^ (j - 1)])
    (hbig : j ≤ 4 * u + r) : 2 ^ (4 * u + r) % 10 ^ j = 2 ^ sexp j w r % 10 ^ j := by
  rw [two_pow_mod_eq_iff hj hbig (sexp_ge j w r), period]
  unfold sexp
  have h2 : u ≡ w % 5 ^ (j - 1) [MOD 5 ^ (j - 1)] := hu.trans (Nat.mod_modEq w _).symm
  have h3 : 4 * u ≡ 4 * (w % 5 ^ (j - 1)) [MOD 4 * 5 ^ (j - 1)] := Nat.ModEq.mul_left' 4 h2
  have h4 : 4 * (w % 5 ^ (j - 1)) ≡ 4 * (w % 5 ^ (j - 1)) + 4 * 5 ^ (j - 1) * j
      [MOD 4 * 5 ^ (j - 1)] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  exact (h3.trans h4).add_right r

/-! ### Points of `ℤ₅` -/

/-- `P(x)` in `ℤ₅`. -/
noncomputable def pv (P : ℤ[X]) (x : ℤ_[5]) : ℤ_[5] := (P.map (Int.castRingHom ℤ_[5])).eval x

/-- The residue of `x` modulo `5^n`, as a natural number below `5^n`. -/
noncomputable def zrep (n : ℕ) (x : ℤ_[5]) : ℕ := (PadicInt.toZModPow n x).val

lemma toZModPow_pv (P : ℤ[X]) (n : ℕ) (x : ℤ_[5]) :
    PadicInt.toZModPow n (pv P x) =
      (P.map (Int.castRingHom (ZMod (5 ^ n)))).eval (PadicInt.toZModPow n x) := by
  unfold pv
  rw [eval_map, eval_map, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

lemma zrep_mod {n m : ℕ} (h : m ≤ n) (x : ℤ_[5]) : zrep m x = zrep n x % 5 ^ m := by
  unfold zrep
  rw [← PadicInt.cast_toZModPow m n h x, ZMod.cast_eq_val, ZMod.val_natCast]

lemma pv_natCast (P : ℤ[X]) (a : ℕ) : pv P (a : ℤ_[5]) = ((P.eval (a : ℤ) : ℤ) : ℤ_[5]) := by
  unfold pv
  rw [eval_map, show ((a : ℕ) : ℤ_[5]) = Int.castRingHom ℤ_[5] (a : ℤ) by simp, eval₂_at_apply]
  rfl

lemma zrep_intCast_of_nonneg {n : ℕ} {z : ℤ} (hz : 0 ≤ z) :
    zrep n (z : ℤ_[5]) = z.toNat % 5 ^ n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  unfold zrep
  rw [map_intCast, Int.cast_natCast, ZMod.val_natCast]
  simp

lemma isOpen_preimage_toZModPow (n : ℕ) (S : Set (ZMod (5 ^ n))) :
    IsOpen (PadicInt.toZModPow n ⁻¹' S) := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨((5 : ℕ) : ℝ) ^ (-(n : ℤ)), by positivity, fun y hy => ?_⟩
  have hd : ‖y - x‖ ≤ ((5 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
    rw [← dist_eq_norm]; exact le_of_lt hy
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero] at hd
  simp only [Set.mem_preimage] at hx ⊢
  rw [hd]
  exact hx

lemma isClosed_preimage_toZModPow (n : ℕ) (S : Set (ZMod (5 ^ n))) :
    IsClosed (PadicInt.toZModPow n ⁻¹' S) := by
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact isOpen_preimage_toZModPow n _

/-- The `x` with zero-free stable ending of width `j`. -/
def Sset (P : ℤ[X]) (r j : ℕ) : Set ℤ_[5] := {x | StableZF j (zrep (j - 1) (pv P x)) r}

lemma Sset_closed (P : ℤ[X]) (r j : ℕ) : IsClosed (Sset P r j) := by
  have : Sset P r j = PadicInt.toZModPow (j - 1) ⁻¹'
      {z | StableZF j ((P.map (Int.castRingHom (ZMod (5 ^ (j - 1))))).eval z).val r} := by
    ext x
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_preimage, zrep, toZModPow_pv]
  rw [this]
  exact isClosed_preimage_toZModPow _ _

lemma Sset_succ (P : ℤ[X]) (r : ℕ) {j : ℕ} (hj : 1 ≤ j) : Sset P r (j + 1) ⊆ Sset P r j := by
  intro x hx
  simp only [Sset, Set.mem_ofPred_eq, StableZF, Nat.add_sub_cancel] at hx ⊢
  set y := pv P x
  set u := zrep j y % 5 ^ j + 5 ^ j * (j + 1) with hu
  have hexp : sexp (j + 1) (zrep j y) r = 4 * u + r := by
    unfold sexp
    rw [hu, Nat.add_sub_cancel]
    ring
  have hcong : u ≡ zrep (j - 1) y [MOD 5 ^ (j - 1)] := by
    rw [zrep_mod (show j - 1 ≤ j by omega) y]
    unfold Nat.ModEq
    rw [hu, show 5 ^ j * (j + 1) = 5 ^ (j - 1) * (5 * (j + 1)) by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj], Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega)), Nat.mod_mod]
  have hbig : j ≤ 4 * u + r := by
    have : j + 1 ≤ 5 ^ j * (j + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hend := ending_eq_sexp hj hcong hbig
  rw [hexp] at hx
  have hw := hx.window (i := 0) (w := j) (by omega)
  rw [pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega)), hend] at hw
  exact hw

/-! ### Polynomial growth -/

lemma eval_map_real (P : ℤ[X]) (a : ℕ) :
    (P.map (Int.castRingHom ℝ)).eval (a : ℝ) = ((P.eval (a : ℤ) : ℤ) : ℝ) := by
  rw [eval_map, show (a : ℝ) = Int.castRingHom ℝ (a : ℤ) by simp, eval₂_at_apply]
  rfl

/-- A polynomial with positive leading coefficient and positive degree is eventually large. -/
lemma eventually_ge_eval (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (B : ℝ) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, B ≤ ((P.eval (a : ℤ) : ℤ) : ℝ) := by
  set PR := P.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdegR : 0 < PR.degree := by
    rw [degree_map_eq_of_injective hinj]
    exact natDegree_pos_iff_degree_pos.1 (by omega)
  have hlcR : 0 ≤ PR.leadingCoeff := by
    rw [leadingCoeff_map_of_injective hinj]
    show (0 : ℝ) ≤ (P.leadingCoeff : ℝ)
    exact_mod_cast hlc.le
  have ht := (PR.tendsto_atTop_of_leadingCoeff_nonneg hdegR hlcR).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop B)
  exact ⟨a₀, fun a ha => by rw [← eval_map_real]; exact ha₀ a ha⟩

/-! ### The nonempty sets and the good point -/

lemma Sset_nonempty (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {r : ℕ}
    (hfail : ∀ K a₀ : ℕ, ∃ a ≥ a₀, ∀ i < K, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) : (Sset P r j).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := eventually_ge_eval P hdeg hlc j
  obtain ⟨a, ha, hdig⟩ := hfail j a₀
  have hPa : (j : ℝ) ≤ ((P.eval (a : ℤ) : ℤ) : ℝ) := ha₀ a ha
  have hPa' : (j : ℤ) ≤ P.eval (a : ℤ) := by exact_mod_cast hPa
  have hnn : 0 ≤ P.eval (a : ℤ) := le_trans (by positivity) hPa'
  refine ⟨(a : ℤ_[5]), ?_⟩
  simp only [Sset, Set.mem_ofPred_eq, StableZF]
  rw [pv_natCast, zrep_intCast_of_nonneg hnn]
  set u := (P.eval (a : ℤ)).toNat with hu
  have hju : j ≤ 4 * u + r := by
    have : (j : ℤ) ≤ (u : ℤ) := by rw [hu, Int.toNat_of_nonneg hnn]; exact hPa'
    omega
  rw [← ending_eq_sexp hj (Nat.mod_modEq u _).symm hju]
  exact ⟨Nat.mod_lt _ (by positivity), fun i hi => by rw [digit_mod_pow hi]; exact hdig i hi⟩

lemma two_pow_lt_ten_pow_pred_of_two_le {e : ℕ} (he : 2 ≤ e) : 2 ^ e < 10 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    rw [pow_succ, show e + 1 - 1 = (e - 1) + 1 by omega, pow_succ]
    omega

/-- At an ordinary integer the stable ending of some width has a zero. -/
lemma not_stableZF_nat (m : ℕ) {r : ℕ} (hr : r < 4) :
    ∃ j, 1 ≤ j ∧ ¬ StableZF j (m % 5 ^ (j - 1)) r := by
  by_cases he : 2 ≤ 4 * m + r
  · refine ⟨4 * m + r, by omega, fun h => ?_⟩
    unfold StableZF at h
    rw [← ending_eq_sexp (by omega) (Nat.mod_modEq m _).symm le_rfl,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (two_pow_lt_ten_pow_pred_of_two_le he)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    apply h.2 (4 * m + r - 1) (by omega)
    unfold digit
    rw [Nat.div_eq_of_lt (two_pow_lt_ten_pow_pred_of_two_le he)]
  · have hm : m = 0 := by omega
    have hr1 : r ≤ 1 := by omega
    subst hm
    refine ⟨13, by norm_num, fun h => ?_⟩
    unfold StableZF at h
    rw [← ending_eq_sexp (u := 5 ^ 12) (by norm_num) (by simp [Nat.ModEq]) (by omega),
      ← ending_eq (by omega) (by omega)] at h
    have hlt := check_base_five r hr
    apply h.2 12 (by norm_num)
    unfold digit
    rw [Nat.div_eq_of_lt hlt]

/-- **The good point.** If no fixed number of trailing digits forces a zero in `2^(4P(a) + r)`,
some `x₀ ∈ ℤ₅` has every stable ending of `2^(4P(x₀) + r)` zero-free and `P'(x₀) ≠ 0`. -/
theorem exists_good_point (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff)
    (hcrit : ∀ x : ℤ_[5], pv (derivative P) x = 0 → ∃ m : ℕ, pv P x = m) {r : ℕ} (hr : r < 4)
    (hfail : ∀ K a₀ : ℕ, ∃ a ≥ a₀, ∀ i < K, digit (2 ^ (4 * (P.eval (a : ℤ)).toNat + r)) i ≠ 0) :
    ∃ x₀ : ℤ_[5], (∀ j, 1 ≤ j → StableZF j (zrep (j - 1) (pv P x₀)) r) ∧
      pv (derivative P) x₀ ≠ 0 := by
  have hinter : (⋂ i : ℕ, Sset P r (i + 1)).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => Sset P r (i + 1))
      (fun i => Sset_succ P r (by omega)) (fun i => Sset_nonempty P hdeg hlc hfail (by omega))
      (Sset_closed P r 1).isCompact (fun i => Sset_closed P r (i + 1))
  obtain ⟨x₀, hx₀⟩ := hinter
  rw [Set.mem_iInter] at hx₀
  have hall : ∀ j, 1 ≤ j → StableZF j (zrep (j - 1) (pv P x₀)) r := fun j hj => by
    have := hx₀ (j - 1)
    rw [Nat.sub_add_cancel hj] at this
    exact this
  refine ⟨x₀, hall, fun hcr => ?_⟩
  obtain ⟨m, hm⟩ := hcrit x₀ hcr
  obtain ⟨j, hj, hnot⟩ := not_stableZF_nat m hr
  apply hnot
  have h := hall j hj
  rw [hm, show ((m : ℕ) : ℤ_[5]) = ((m : ℤ) : ℤ_[5]) by simp,
    zrep_intCast_of_nonneg (by positivity)] at h
  simpa using h

end ZeroFreePowers
