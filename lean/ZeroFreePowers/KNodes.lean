import ZeroFreePowers.KBound

/-!
# Certified upper bounds for `K` at the nodes `m / 10240`

For `0 ≤ m ≤ 10240`, `Kup m` is an integer with `K(m/10240) ≤ Kup m / 10^12` (`Kf_node_le`).
It is computed from a rational enclosure of `cos(2πm/10240)`: reduce to the first quadrant,
evaluate the Taylor polynomial `T₁₆` at `x = π₋ m'/5120` with `π₋ = 3.141592653589793`, and add
the Taylor remainder and the error of `π₋`. Then `K = |P(cos)|` with `P` Lipschitz on `[-2, 2]`.
-/

namespace ZeroFreePowers

open Real

/-- `π₋ = 3.141592653589793 < π`. -/
def piLo : ℚ := 3141592653589793 / 10 ^ 15

lemma piLo_le : (piLo : ℝ) ≤ π := by
  have := Real.pi_gt_d20
  unfold piLo; push_cast; linarith

lemma pi_le_piLo_add : π ≤ (piLo : ℝ) + 1 / 10 ^ 15 := by
  have := Real.pi_lt_d20
  unfold piLo; push_cast; linarith

/-- The Taylor polynomial `T₁₆` over `ℚ`. -/
def taylorCosQ (t : ℚ) : ℚ :=
  let u := t ^ 2
  1 - u / 2 * (1 - u / 12 * (1 - u / 30 * (1 - u / 56 * (1 - u / 90 * (1 - u / 132 *
    (1 - u / 182))))))

lemma taylorCosQ_cast (t : ℚ) : (taylorCosQ t : ℝ) = taylorCos t := by
  unfold taylorCosQ taylorCos
  push_cast
  ring

/-- The point `π₋ m / 5120`. -/
def xq (m : ℕ) : ℚ := piLo * m / 5120

/-- The center of the enclosure of `cos(π m / 5120)`, for `m ≤ 2560`. -/
def cosC (m : ℕ) : ℚ := taylorCosQ (xq m)

/-- The radius of the enclosure of `cos(π m / 5120)`, for `m ≤ 2560`. -/
def cosE (m : ℕ) : ℚ := 2 * xq m ^ 16 / 20922789888000 + 1 / 10 ^ 15 * m / 5120

lemma xq_nonneg (m : ℕ) : 0 ≤ xq m := by unfold xq piLo; positivity

lemma xq_le_two {m : ℕ} (hm : m ≤ 2560) : xq m ≤ 2 := by
  unfold xq piLo
  have : (m : ℚ) ≤ 2560 := by exact_mod_cast hm
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

lemma cos_quarter {m : ℕ} (hm : m ≤ 2560) :
    |Real.cos (π * m / 5120) - cosC m| ≤ cosE m := by
  have hx0 := xq_nonneg m
  have hx2 := xq_le_two hm
  have hx0' : (0 : ℝ) ≤ xq m := by exact_mod_cast hx0
  have hx2' : (xq m : ℝ) ≤ 2 := by exact_mod_cast hx2
  -- the error from `π₋`
  have h1 : |Real.cos (π * m / 5120) - Real.cos (xq m)| ≤ 1 / 10 ^ 15 * m / 5120 := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rw [show (xq m : ℝ) = piLo * m / 5120 by unfold xq; push_cast; ring]
    rw [abs_le]
    have := piLo_le
    have := pi_le_piLo_add
    constructor <;> nlinarith
  -- the Taylor remainder
  have h2 : |Real.cos (xq m) - taylorCos (xq m)| ≤ 2 * (xq m : ℝ) ^ 16 / 20922789888000 := by
    have := cos_taylor (t := (xq m : ℝ)) (by rw [abs_of_nonneg hx0']; linarith)
    rw [abs_of_nonneg hx0'] at this
    have hf : ((Nat.factorial 16 : ℕ) : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
    rw [hf] at this
    exact this
  rw [cosC, taylorCosQ_cast, cosE]
  push_cast
  calc |Real.cos (π * m / 5120) - taylorCos (xq m)|
      ≤ |Real.cos (π * m / 5120) - Real.cos (xq m)| + |Real.cos (xq m) - taylorCos (xq m)| := by
        rw [show Real.cos (π * m / 5120) - taylorCos (xq m) = (Real.cos (π * m / 5120) -
          Real.cos (xq m)) + (Real.cos (xq m) - taylorCos (xq m)) by ring]
        exact abs_add_le _ _
    _ ≤ 1 / 10 ^ 15 * m / 5120 + 2 * (xq m : ℝ) ^ 16 / 20922789888000 := add_le_add h1 h2
    _ = _ := by ring

lemma cosE_le_one {m : ℕ} (hm : m ≤ 2560) : cosE m ≤ 1 := by
  unfold cosE
  have hx0 := xq_nonneg m
  have hx2 := xq_le_two hm
  have h16 : xq m ^ 16 ≤ 2 ^ 16 := pow_le_pow_left₀ hx0 hx2 16
  have : (m : ℚ) ≤ 2560 := by exact_mod_cast hm
  nlinarith

/-! ### All nodes -/

/-- The first-quadrant index for the node `m`. -/
def quad (m : ℕ) : ℕ := if m ≤ 5120 then m else 10240 - m

/-- The center of the enclosure of `cos(2π m/10240)`. -/
def nodeC (m : ℕ) : ℚ := if quad m ≤ 2560 then cosC (quad m) else -cosC (5120 - quad m)

/-- The radius of the enclosure of `cos(2π m/10240)`. -/
def nodeE (m : ℕ) : ℚ := if quad m ≤ 2560 then cosE (quad m) else cosE (5120 - quad m)

lemma cos_quad {m : ℕ} (hm : m ≤ 10240) :
    Real.cos (2 * π * ((m : ℝ) / 10240)) = Real.cos (π * (quad m : ℕ) / 5120) := by
  unfold quad
  split_ifs with h
  · congr 1; ring
  · rw [Nat.cast_sub hm]
    rw [show π * ((10240 : ℕ) - (m : ℝ)) / 5120 = 2 * π - 2 * π * ((m : ℝ) / 10240) by
      push_cast; ring, Real.cos_two_pi_sub]

lemma node_spec {m : ℕ} (hm : m ≤ 10240) :
    |Real.cos (2 * π * ((m : ℝ) / 10240)) - nodeC m| ≤ nodeE m ∧ nodeE m ≤ 1 := by
  rw [cos_quad hm]
  have hq : quad m ≤ 5120 := by unfold quad; split_ifs <;> omega
  unfold nodeC nodeE
  split_ifs with h
  · exact ⟨by exact_mod_cast cos_quarter h, cosE_le_one h⟩
  · have h' : 5120 - quad m ≤ 2560 := by omega
    refine ⟨?_, cosE_le_one h'⟩
    have := cos_quarter h'
    rw [Nat.cast_sub hq] at this
    rw [show π * ((quad m : ℕ) : ℝ) / 5120 = π - π * (((5120 : ℕ) : ℝ) - (quad m : ℕ)) / 5120 by
      push_cast; ring, Real.cos_pi_sub]
    push_cast at this ⊢
    rw [show -Real.cos (π * (5120 - (quad m : ℝ)) / 5120) - -(cosC (5120 - quad m) : ℝ) =
      -(Real.cos (π * (5120 - (quad m : ℝ)) / 5120) - cosC (5120 - quad m)) by ring, abs_neg]
    exact this

/-! ### The polynomial `P` -/

/-- `P` over `ℚ`. -/
def PpolyQ (y : ℚ) : ℚ := 16 * y ^ 4 + 8 * y ^ 3 - 12 * y ^ 2 - 4 * y + 1

lemma PpolyQ_cast (y : ℚ) : (PpolyQ y : ℝ) = Ppoly y := by
  unfold PpolyQ Ppoly; push_cast; ring

lemma Ppoly_lip {y c : ℝ} (hy : |y| ≤ 2) (hc : |c| ≤ 2) :
    |Ppoly y - Ppoly c| ≤ 660 * |y - c| := by
  have hfac : Ppoly y - Ppoly c = (y - c) * (16 * (y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3) +
      8 * (y ^ 2 + y * c + c ^ 2) - 12 * (y + c) - 4) := by unfold Ppoly; ring
  rw [hfac, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  set a := |y|
  set b := |c|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have t1 : |y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3| ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
    calc _ ≤ |y ^ 3| + |y ^ 2 * c| + |y * c ^ 2| + |c ^ 3| := by
          refine (abs_add_le _ _).trans ?_; gcongr
          refine (abs_add_le _ _).trans ?_; gcongr
          exact abs_add_le _ _
      _ = _ := by simp only [abs_mul, abs_pow, a, b]
  have t2 : |y ^ 2 + y * c + c ^ 2| ≤ a ^ 2 + a * b + b ^ 2 := by
    calc _ ≤ |y ^ 2| + |y * c| + |c ^ 2| := by
          refine (abs_add_le _ _).trans ?_; gcongr
          exact abs_add_le _ _
      _ = _ := by simp only [abs_mul, abs_pow, a, b]
  have t3 : |y + c| ≤ a + b := abs_add_le _ _
  have b1 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 32 := by
    have : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 2 ^ 3 + 2 ^ 2 * 2 + 2 * 2 ^ 2 + 2 ^ 3 := by
      gcongr
    linarith
  have b2 : a ^ 2 + a * b + b ^ 2 ≤ 12 := by
    have : a ^ 2 + a * b + b ^ 2 ≤ 2 ^ 2 + 2 * 2 + 2 ^ 2 := by gcongr
    linarith
  have habs : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v => by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  calc |16 * (y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3) + 8 * (y ^ 2 + y * c + c ^ 2) -
        12 * (y + c) - 4|
      ≤ |16 * (y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3) + 8 * (y ^ 2 + y * c + c ^ 2) -
          12 * (y + c)| + |(4 : ℝ)| := habs _ _
    _ ≤ |16 * (y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3) + 8 * (y ^ 2 + y * c + c ^ 2)| +
          |12 * (y + c)| + |(4 : ℝ)| := by gcongr; exact habs _ _
    _ ≤ |16 * (y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3)| + |8 * (y ^ 2 + y * c + c ^ 2)| +
          |12 * (y + c)| + |(4 : ℝ)| := by gcongr; exact abs_add_le _ _
    _ = 16 * |y ^ 3 + y ^ 2 * c + y * c ^ 2 + c ^ 3| + 8 * |y ^ 2 + y * c + c ^ 2| +
          12 * |y + c| + 4 := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
          abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (by norm_num : (0 : ℝ) < 12),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 16 * 32 + 8 * 12 + 12 * 4 + 4 := by
        have := t1.trans b1
        have := t2.trans b2
        linarith
    _ = 660 := by norm_num

/-! ### The node bounds -/

/-- The rational upper bound `|P(c)| + 660 e` at the node `m`. -/
def Kbnd (m : ℕ) : ℚ := |PpolyQ (nodeC m)| + 660 * nodeE m

lemma Kf_node_le_Kbnd {m : ℕ} (hm : m ≤ 10240) : Kf ((m : ℝ) / 10240) ≤ Kbnd m := by
  obtain ⟨h1, h2⟩ := node_spec hm
  rw [Kf_eq_poly]
  set y := Real.cos (2 * π * ((m : ℝ) / 10240))
  have hy : |y| ≤ 1 := Real.abs_cos_le_one _
  have hc : |(nodeC m : ℝ)| ≤ 2 := by
    have : |(nodeC m : ℝ)| ≤ |y| + |y - nodeC m| := by
      have := abs_sub_abs_le_abs_sub (nodeC m : ℝ) y
      rw [abs_sub_comm (nodeC m : ℝ) y] at this
      linarith
    have h2' : (nodeE m : ℝ) ≤ 1 := by exact_mod_cast h2
    linarith
  have hlip := Ppoly_lip (y := y) (c := (nodeC m : ℝ)) (by linarith) hc
  unfold Kbnd
  push_cast
  rw [PpolyQ_cast]
  calc |Ppoly y| ≤ |Ppoly (nodeC m)| + |Ppoly y - Ppoly (nodeC m)| := by
        have := abs_sub_abs_le_abs_sub (Ppoly y) (Ppoly (nodeC m))
        linarith
    _ ≤ |Ppoly (nodeC m)| + 660 * nodeE m := by
        have : 660 * |y - nodeC m| ≤ 660 * (nodeE m : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact_mod_cast h1
        linarith

/-- The integer bound at scale `10^12`. -/
def Kup (m : ℕ) : ℤ := ⌈Kbnd m * 10 ^ 12⌉

/-- **The node bounds.** `K(m/10240) ≤ Kup m / 10^12` for `m ≤ 10240`. -/
theorem Kf_node_le {m : ℕ} (hm : m ≤ 10240) : Kf ((m : ℝ) / 10240) ≤ (Kup m : ℝ) / 10 ^ 12 := by
  refine (Kf_node_le_Kbnd hm).trans ?_
  rw [le_div_iff₀ (by norm_num)]
  have := Int.le_ceil (Kbnd m * 10 ^ 12)
  unfold Kup
  exact_mod_cast this

end ZeroFreePowers
