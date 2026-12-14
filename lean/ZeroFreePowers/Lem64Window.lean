import ZeroFreePowers.Lem64Phase

/-!
# Lemma 6.4, part D: the factors of the KMS inequality

* `factor_window`: if `s t ≤ 2(γ - v) ≤ 3 s t`, then with `q = 5^(γ - v)` and `P = 5^s`,
  `min(1, q^(-1/2) + P^(-t) q^(1/2)) ≤ 2 exp(-(t/4) s log 5)`.
* `prod_window_le`: the product over `1 ≤ t ≤ D` of factors in `[0, 1]` is at most the product over
  a window `W`, hence at most `2^|W| exp(-(s log 5) ∑_{t ∈ W} t / 4)`.
-/

namespace ZeroFreePowers

open Finset

lemma five_pow_rpow (n : ℕ) (y : ℝ) : ((5 ^ n : ℕ) : ℝ) ^ y = Real.exp (y * (n * Real.log 5)) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  push_cast
  rw [Real.log_pow]
  ring_nf

lemma factor_window {s t γ v : ℕ} (hlo : s * t ≤ 2 * (γ - v)) (hhi : 2 * (γ - v) ≤ 3 * (s * t)) :
    min 1 ((((5 ^ (γ - v) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) +
        (((5 ^ s : ℕ) : ℝ)) ^ (-(t : ℝ)) * (((5 ^ (γ - v) : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) ≤
      2 * Real.exp (-((t : ℝ) / 4 * (s * Real.log 5))) := by
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine (min_le_right _ _).trans ?_
  rw [five_pow_rpow, five_pow_rpow, five_pow_rpow, ← Real.exp_add]
  have hlo' : (s : ℝ) * t ≤ 2 * ((γ - v : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi' : 2 * ((γ - v : ℕ) : ℝ) ≤ 3 * ((s : ℝ) * t) := by exact_mod_cast hhi
  have h1 : Real.exp (-(1 / 2 : ℝ) * (((γ - v : ℕ) : ℝ) * Real.log 5)) ≤
      Real.exp (-((t : ℝ) / 4 * (s * Real.log 5))) := by
    apply Real.exp_le_exp.2
    nlinarith
  have h2 : Real.exp (-(t : ℝ) * (s * Real.log 5) + 1 / 2 * (((γ - v : ℕ) : ℝ) * Real.log 5)) ≤
      Real.exp (-((t : ℝ) / 4 * (s * Real.log 5))) := by
    apply Real.exp_le_exp.2
    nlinarith
  linarith

/-- **The product of the factors.** -/
lemma prod_window_le {D : ℕ} (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) {θ : ℝ}
    (W : Finset ℕ) (hW : W ⊆ Icc 1 D) (hWf : ∀ t ∈ W, f t ≤ 2 * Real.exp (-((t : ℝ) / 4 * θ))) :
    ∏ t ∈ Icc 1 D, f t ≤ 2 ^ W.card * Real.exp (-(θ * ∑ t ∈ W, (t : ℝ) / 4)) := by
  rw [← Finset.prod_sdiff hW]
  have h1 : ∏ t ∈ Icc 1 D \ W, f t ≤ 1 :=
    Finset.prod_le_one (fun t _ => hf0 t) (fun t _ => hf1 t)
  have h2 : ∏ t ∈ W, f t ≤ ∏ t ∈ W, (2 * Real.exp (-((t : ℝ) / 4 * θ))) :=
    Finset.prod_le_prod (fun t _ => hf0 t) hWf
  have h3 : ∏ t ∈ W, (2 * Real.exp (-((t : ℝ) / 4 * θ))) =
      2 ^ W.card * Real.exp (-(θ * ∑ t ∈ W, (t : ℝ) / 4)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have h0 : 0 ≤ ∏ t ∈ W, f t := Finset.prod_nonneg (fun t _ => hf0 t)
  calc (∏ t ∈ Icc 1 D \ W, f t) * ∏ t ∈ W, f t ≤ 1 * ∏ t ∈ W, f t :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = ∏ t ∈ W, f t := one_mul _
    _ ≤ _ := h2.trans h3.le

lemma kms_factor_nonneg (q P t : ℕ) :
    0 ≤ min 1 ((q : ℝ) ^ (-(1 / 2 : ℝ)) + (P : ℝ) ^ (-(t : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ)) :=
  le_min zero_le_one (by positivity)

end ZeroFreePowers
