import ZeroFreePowers.VanDerCorput
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Weyl differencing

`PolyLead k α f` says that `f : ℕ → ℝ` behaves like a polynomial of degree at most `k` with
coefficient `α` at `t^k`, expressed through differences: every difference `f(t+b) - f(t)` has
degree at most `k - 1` with coefficient `k b α`. Polynomials qualify (`polyLead_of_poly`).

`weyl_bound`: if `‖k! α b₁ ⋯ b_{k-1}‖ ≥ η` (distance to the nearest integer) for all shifts
`1 ≤ bᵢ < H`, then `‖∑_{t<T} e(f t)‖ ≤ T (C_k X)^{2^{1-k}}` with
`X = 1/H + 1/(ηT) + H/T`.
-/

namespace ZeroFreePowers

open Finset Polynomial

/-- `f` has degree at most `k` and coefficient `α` at `t^k`, through differences. -/
def PolyLead : ℕ → ℝ → (ℕ → ℝ) → Prop
  | 0, α, f => ∀ t, f t = α
  | k + 1, α, f => ∀ b : ℕ, PolyLead k ((k + 1) * b * α) (fun t => f (t + b) - f t)

lemma hasseDeriv_eval_of_le {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) (b : ℝ) :
    (hasseDeriv n P).eval b = P.coeff n := by
  have hd : (hasseDeriv n P).natDegree ≤ 0 := by rw [natDegree_hasseDeriv]; omega
  rw [eq_C_of_natDegree_le_zero hd, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]

lemma hasseDeriv_eval_of_le_succ {P : ℝ[X]} {k : ℕ} (h : P.natDegree ≤ k + 1) (b : ℝ) :
    (hasseDeriv k P).eval b = P.coeff k + (k + 1) * P.coeff (k + 1) * b := by
  have hd : (hasseDeriv k P).natDegree < 2 := by rw [natDegree_hasseDeriv]; omega
  rw [eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_coeff,
    hasseDeriv_coeff, zero_add, Nat.choose_self, show 1 + k = k + 1 by ring, Nat.choose_succ_self_right,
    pow_zero, pow_one]
  push_cast
  ring

/-- Polynomials of degree at most `k` satisfy `PolyLead k (coeff k)`. -/
theorem polyLead_of_poly : ∀ (k : ℕ) (P : ℝ[X]), P.natDegree ≤ k →
    PolyLead k (P.coeff k) (fun t => P.eval (t : ℝ))
  | 0, P, h => fun t => by
    show P.eval (t : ℝ) = P.coeff 0
    conv_lhs => rw [eq_C_of_natDegree_le_zero h]
    rw [eval_C]
  | k + 1, P, h => fun b => by
    set P' := taylor (b : ℝ) P - P with hP'
    have hcoeff : ∀ n, P'.coeff n = (hasseDeriv n P).eval (b : ℝ) - P.coeff n := fun n => by
      rw [hP', coeff_sub, taylor_coeff]
    have hdeg : P'.natDegree ≤ k := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hcoeff, hasseDeriv_eval_of_le (by omega), sub_self]
    have htop : P'.coeff k = (k + 1) * b * P.coeff (k + 1) := by
      rw [hcoeff, hasseDeriv_eval_of_le_succ h]
      ring
    have hfun : (fun t : ℕ => P.eval ((t + b : ℕ) : ℝ) - P.eval (t : ℝ)) =
        fun t : ℕ => P'.eval (t : ℝ) := by
      funext t
      rw [hP', eval_sub, taylor_eval]
      push_cast
      ring_nf
    have := polyLead_of_poly k P' hdeg
    rw [htop] at this
    convert this using 2

/-- `t ↦ α (a₀ + Q t)^d` has degree `d` and leading coefficient `α Q^d`. -/
theorem polyLead_pow (d : ℕ) (α a₀ Q : ℝ) :
    PolyLead d (α * Q ^ d) (fun t => α * (a₀ + Q * t) ^ d) := by
  set P : ℝ[X] := C α * (C a₀ + C Q * X) ^ d with hP
  have hlin : (C a₀ + C Q * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hdeg : P.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    calc d * (C a₀ + C Q * X).natDegree ≤ d * 1 := Nat.mul_le_mul_left _ hlin
      _ = d := mul_one d
  have hcoeff : P.coeff d = α * Q ^ d := by
    rw [hP, coeff_C_mul]
    have := coeff_pow_of_natDegree_le (m := d) hlin
    rw [mul_one] at this
    rw [this]
    simp
  have := polyLead_of_poly d P hdeg
  rw [hcoeff] at this
  convert this using 2 with t
  simp [hP]

/-- A function of degree at most one is linear. -/
lemma polyLead_one {α : ℝ} {f : ℕ → ℝ} (h : PolyLead 1 α f) (t : ℕ) : f t = α * t + f 0 := by
  have := h t 0
  simp only [zero_add, Nat.cast_zero] at this
  linarith

/-- The exponent `2^{1-k}`. -/
noncomputable def wexp (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k - 1)

lemma wexp_pos (k : ℕ) : 0 < wexp k := by unfold wexp; positivity

lemma wexp_le_one (k : ℕ) : wexp k ≤ 1 := by
  unfold wexp; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma wexp_succ {k : ℕ} (hk : 1 ≤ k) : wexp (k + 1) = wexp k / 2 := by
  unfold wexp
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
  ring

/-- The quantity `X = 1/H + 1/(ηT) + H/T`. -/
noncomputable def wX (H T : ℕ) (η : ℝ) : ℝ := 1 / H + 1 / (η * T) + H / T

lemma wX_nonneg (H T : ℕ) {η : ℝ} (hη : 0 < η) : 0 ≤ wX H T η := by
  unfold wX; positivity

/-- The hypothesis on the differenced linear coefficients. -/
def ShiftGood (k : ℕ) (α : ℝ) (H : ℕ) (η : ℝ) : Prop :=
  ∀ bs : List ℕ, bs.length = k - 1 → (∀ b ∈ bs, 1 ≤ b ∧ b < H) →
    η ≤ dZ ((k.factorial : ℝ) * α * (bs.prod : ℝ))

lemma shiftGood_diff {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {H : ℕ} {η : ℝ}
    (h : ShiftGood (k + 1) α H η) {m : ℕ} (hm1 : 1 ≤ m) (hmH : m < H) :
    ShiftGood k ((k + 1) * m * α) H η := by
  intro bs hlen hbs
  have := h (m :: bs) (by rw [List.length_cons, hlen]; omega) (by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨hm1, hmH⟩
    · exact hbs b hb)
  convert this using 2
  rw [List.prod_cons, Nat.factorial_succ]
  push_cast
  ring

/-- **Weyl's bound** for phases of degree `k`. -/
theorem weyl_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : ℝ) (f : ℕ → ℝ), PolyLead k α f → ∀ (T H : ℕ) (η : ℝ), 1 ≤ H →
      0 < η → ShiftGood k α H η →
      ‖∑ t ∈ range T, ex (f t)‖ ≤ T * (C * wX H T η) ^ wexp k := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, fun α f hf T H η hH hη hgood => ?_⟩
    have hα : η ≤ dZ α := by simpa using hgood [] rfl (by simp)
    have hlin : ∑ t ∈ range T, ex (f t) = ∑ t ∈ range T, ex (α * t + f 0) :=
      Finset.sum_congr rfl fun t _ => by rw [polyLead_one hf t]
    rw [hlin]
    have h1 := norm_geom_ex_le α (f 0) T (lt_of_lt_of_le hη hα)
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have h2 : 1 / (2 * dZ α) ≤ T * (1 * wX H T η) ^ wexp 1 := by
      rw [show wexp 1 = 1 by simp [wexp], Real.rpow_one, one_mul]
      unfold wX
      have h3 : 1 / (2 * dZ α) ≤ 1 / η := by
        rw [div_le_div_iff₀ (by linarith [lt_of_lt_of_le hη hα]) hη]; linarith [dZ_nonneg α]
      have h4 : T * (1 / (η * T)) = 1 / η := by field_simp
      have h5 : 0 ≤ T * (1 / (H : ℝ) + (H : ℝ) / T) := by positivity
      nlinarith
    exact h1.trans h2
  | succ k hk ih =>
    obtain ⟨Ck, hCk1, hCk⟩ := ih
    set Cn : ℝ := 4 ^ (2 ^ (k - 1) : ℕ) * (2 * Ck) with hCn
    have hCn1 : 2 ≤ Cn := by
      have : (1 : ℝ) ≤ 4 ^ (2 ^ (k - 1) : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    refine ⟨Cn, by linarith, fun α f hf T H η hH hη hgood => ?_⟩
    set X := wX H T η with hX
    have hX0 : 0 ≤ X := wX_nonneg H T hη
    have he := wexp_pos (k + 1)
    -- the trivial bound covers `C X ≥ 1`
    have htriv : ‖∑ t ∈ range T, ex (f t)‖ ≤ T := by
      calc ‖∑ t ∈ range T, ex (f t)‖ ≤ ∑ t ∈ range T, ‖ex (f t)‖ := norm_sum_le _ _
        _ = T := by simp [norm_ex]
    rcases Nat.eq_zero_or_pos T with hT0 | hT0
    · subst hT0
      simp
    by_cases hbig : 1 ≤ Cn * X
    · calc ‖∑ t ∈ range T, ex (f t)‖ ≤ T := htriv
        _ = T * 1 := (mul_one _).symm
        _ ≤ T * (Cn * X) ^ wexp (k + 1) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hbig he.le) (Nat.cast_nonneg _)
    push Not at hbig
    have hX1 : X < 1 := by nlinarith
    -- now `T ≥ 2H` (otherwise `H/T > 1/2`)
    have hpos1 : 0 < 1 / (H : ℝ) := by
      have : (0 : ℝ) < H := by exact_mod_cast hH
      positivity
    have hpos2 : 0 ≤ 1 / (η * T) := by positivity
    have hpos3 : 0 ≤ (H : ℝ) / T := by positivity
    have hXdef : X = 1 / H + 1 / (η * T) + H / T := by rw [hX]; rfl
    have hT2H : 2 * H ≤ T := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 : ℝ) / 2 < H / T := by
        rw [lt_div_iff₀ (by exact_mod_cast hT0)]
        have : (T : ℝ) < 2 * H := by exact_mod_cast hlt
        linarith
      have : (1 : ℝ) / 2 < X := by rw [hXdef]; linarith
      nlinarith
    have hTpos : (0 : ℝ) < T := by
      have : 0 < T := by omega
      exact_mod_cast this
    have hHT : (2 * H : ℝ) ≤ T := by exact_mod_cast hT2H
    -- the correlations, by the inductive hypothesis
    have hm_bound : ∀ m, 1 ≤ m → m < H → ‖corr f T m‖ ≤ T * (Ck * (2 * X)) ^ wexp k := by
      intro m hm1 hmH
      have hmT : m ≤ T := by omega
      have h1 := hCk ((k + 1) * m * α) (fun t => f (t + m) - f t) (hf m) (T - m) H η hH hη
        (shiftGood_diff hk hgood hm1 hmH)
      have hcorr : corr f T m = ∑ t ∈ range (T - m), ex ((fun t => f (t + m) - f t) t) := rfl
      rw [hcorr]
      refine h1.trans ?_
      have hTm : ((T - m : ℕ) : ℝ) = T - m := by push_cast [Nat.cast_sub hmT]; ring
      have hmH' : (m : ℝ) < H := by exact_mod_cast hmH
      have hTm2 : (T : ℝ) / 2 ≤ ((T - m : ℕ) : ℝ) := by rw [hTm]; linarith
      have hTmpos : (0 : ℝ) < ((T - m : ℕ) : ℝ) := by linarith
      have hXle : wX H (T - m) η ≤ 2 * X := by
        unfold wX
        rw [hXdef]
        have e1 : 1 / (η * ((T - m : ℕ) : ℝ)) ≤ 2 * (1 / (η * T)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have e2 : (H : ℝ) / ((T - m : ℕ) : ℝ) ≤ 2 * (H / T) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hTmpos hTpos]
          have : (0 : ℝ) ≤ H := Nat.cast_nonneg _
          nlinarith
        linarith
      have hX' : 0 ≤ wX H (T - m) η := wX_nonneg H (T - m) hη
      exact mul_le_mul (by rw [hTm]; linarith)
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hXle (by linarith))
          (wexp_pos k).le) (by positivity) (by positivity)
    have hM0 : (0 : ℝ) ≤ T * (Ck * (2 * X)) ^ wexp k := by positivity
    have hv := vdc f T H hH _ hM0 hm_bound
    have hXpos : 0 < X := by rw [hXdef]; linarith
    have hXY : X ≤ (Ck * (2 * X)) ^ wexp k := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ wexp k := Real.rpow_le_rpow_of_exponent_ge hXpos hX1.le (wexp_le_one k)
        _ ≤ (Ck * (2 * X)) ^ wexp k := Real.rpow_le_rpow hXpos.le (by nlinarith) (wexp_pos k).le
    set Y := (Ck * (2 * X)) ^ wexp k with hY
    have hS2 : ‖∑ t ∈ range T, ex (f t)‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 * Y := by
      have h1H : 1 / (H : ℝ) ≤ X := by rw [hXdef]; linarith
      have hTH : (T : ℝ) / H ≤ T * Y := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (h1H.trans hXY) hTpos.le
      have hHle : (H : ℝ) ≤ T := by
        have : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        linarith
      calc ‖∑ t ∈ range T, ex (f t)‖ ^ 2 ≤ (T + H) * (T / H + T * Y) := hv
        _ ≤ (2 * T) * (T * Y + T * Y) := by
            apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 4 * (T : ℝ) ^ 2 * Y := by ring
    have h4 : ((4 : ℝ) ^ (2 ^ (k - 1) : ℕ)) ^ wexp k = 4 := by
      unfold wexp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - 1) = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [this, Real.rpow_one]
    have hCnX : (Cn * X) ^ wexp k = 4 * Y := by
      rw [hCn, hY, show (4 : ℝ) ^ (2 ^ (k - 1) : ℕ) * (2 * Ck) * X =
        (4 : ℝ) ^ (2 ^ (k - 1) : ℕ) * (Ck * (2 * X)) by ring,
        Real.mul_rpow (by positivity) (by positivity), h4]
    calc ‖∑ t ∈ range T, ex (f t)‖ = Real.sqrt (‖∑ t ∈ range T, ex (f t)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((T : ℝ) ^ 2 * (Cn * X) ^ wexp k) :=
          Real.sqrt_le_sqrt (by rw [hCnX]; linarith)
      _ = T * Real.sqrt ((Cn * X) ^ wexp k) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hTpos.le]
      _ = T * (Cn * X) ^ wexp (k + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), wexp_succ hk]
          congr 2
          ring

end ZeroFreePowers
