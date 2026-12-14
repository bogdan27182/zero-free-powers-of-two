import ZeroFreePowers.CertH0

/-!
# Certificate 2: the `L¹` norm

`∑_{z<10^m} W_m(z,t) ≤ 1050843 · 1.8377^m` for `0 ≤ t < 1` (`certRho`).

The witness is a positive piecewise constant function `g` on the `256` cells of `[0,1)`
(`rhoW`). The kernel checks `L g ≤ 1.8377 g` cell by cell (`checkRho`), with the node bounds
and the chord bound for `K`. Positivity of the digit transfer operator `L` gives the bound.
-/

namespace ZeroFreePowers

open Finset

/-- The witness: values of `g` on the `256` cells, scaled by `10^6`. -/
def rhoW : List ℕ := [
  963697, 963677, 963620, 963518, 963311, 963129, 962999, 962738, 962401, 962059, 961665, 961243, 
  960768, 960264, 959656, 959074, 958565, 957904, 957164, 956422, 955598, 954776, 953881, 952979, 
  952004, 951023, 950119, 949061, 948617, 950752, 952766, 954776, 956670, 958556, 960359, 962124, 
  963967, 965609, 967119, 968636, 969974, 971367, 972624, 973891, 975104, 976249, 977470, 978493, 
  979381, 980278, 981013, 981786, 982388, 983035, 983654, 984180, 985001, 987244, 989331, 991440, 
  993410, 995384, 997182, 999018, 1000832, 1002534, 1004323, 1005891, 1007325, 1008758, 1009989, 
  1011284, 1012388, 1013545, 1014707, 1015729, 1016848, 1017735, 1018493, 1019243, 1019768, 
  1020381, 1020790, 1021264, 1021752, 1023037, 1024891, 1026509, 1028013, 1029490, 1030738, 
  1032074, 1033209, 1034403, 1035626, 1036679, 1037797, 1038707, 1039512, 1040280, 1040804, 
  1041429, 1041847, 1042329, 1042869, 1043209, 1043650, 1043847, 1043936, 1043991, 1043816, 
  1043801, 1043592, 1043486, 1044576, 1045476, 1046501, 1047258, 1047932, 1048546, 1048904, 
  1049373, 1049641, 1049966, 1050341, 1050521, 1050807, 1050843, 1050843, 1050807, 1050521, 
  1050341, 1049966, 1049641, 1049373, 1048904, 1048546, 1047932, 1047258, 1046501, 1045476, 
  1044576, 1043486, 1043592, 1043801, 1043816, 1043991, 1043936, 1043847, 1043650, 1043209, 
  1042869, 1042329, 1041847, 1041429, 1040804, 1040280, 1039512, 1038707, 1037797, 1036679, 
  1035626, 1034403, 1033209, 1032074, 1030738, 1029490, 1028013, 1026509, 1024891, 1023037, 
  1021752, 1021264, 1020790, 1020381, 1019768, 1019243, 1018493, 1017735, 1016848, 1015729, 
  1014707, 1013545, 1012388, 1011284, 1009989, 1008758, 1007325, 1005891, 1004323, 1002534, 
  1000832, 999018, 997182, 995384, 993410, 991440, 989331, 987244, 985001, 984180, 983654, 
  983035, 982388, 981786, 981013, 980278, 979381, 978493, 977470, 976249, 975104, 973891, 972624, 
  971367, 969974, 968636, 967119, 965609, 963967, 962124, 960359, 958556, 956670, 954776, 952766, 
  950752, 948617, 949061, 950119, 951023, 952004, 952979, 953881, 954776, 955598, 956422, 957164, 
  957904, 958565, 959074, 959656, 960264, 960768, 961243, 961665, 962059, 962401, 962738, 962999, 
  963129, 963311, 963518, 963620, 963677, 963697]

/-- `g` on the cell `k`. -/
def wAt (k : ℕ) : ℕ := rhoW.getD k 0

/-- The kernel check behind Certificate 2 (`N = 256`; node `4(256 d + i)`). -/
def checkRho : Bool :=
  (List.range 256).all fun i =>
    decide ((max (∑ d ∈ range 10, Kup (4 * (256 * d + i)) * (wAt ((256 * d + i) / 10) : ℤ))
      (∑ d ∈ range 10, Kup (4 * (256 * d + i) + 4) * (wAt ((256 * d + i) / 10) : ℤ))) +
      45185090 * ∑ d ∈ range 10, (wAt ((256 * d + i) / 10) : ℤ) ≤ 18377 * 10 ^ 9 * (wAt i : ℤ)) &&
    decide (1 ≤ wAt i) && decide (wAt i ≤ 1050843)

theorem checkRho_eq_true : checkRho = true := by decide +kernel

/-- The transfer recursion `∑_z W_(m+1)(z,t) = ∑_{d<10} K((d+t)/10)/10 · ∑_z W_m(z, (d+t)/10)`. -/
lemma Wsum_succ (m : ℕ) (t : ℝ) :
    Wsum (m + 1) t = ∑ d ∈ range 10, Kf ((d + t) / 10) / 10 * Wsum m ((d + t) / 10) := by
  unfold Wsum
  rw [show m + 1 = 1 + m by ring, sum_range_ten_pow_add, pow_one]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [show (10 : ℕ) * z = 10 ^ 1 * z by ring, Wt_add, Wt_one, pow_one]

lemma floor_cell {t : ℝ} (ht0 : 0 ≤ t) {d : ℕ} :
    ⌊256 * ((d + t) / 10)⌋₊ = (256 * d + ⌊256 * t⌋₊) / 10 := by
  set i := ⌊256 * t⌋₊ with hi
  have hi1 : (i : ℝ) ≤ 256 * t := Nat.floor_le (by positivity)
  have hi2 : 256 * t < i + 1 := Nat.lt_floor_add_one _
  rw [Nat.floor_eq_iff (by positivity)]
  set n := (256 * d + i) / 10 with hn
  have h1 : 10 * n ≤ 256 * d + i := Nat.mul_div_le _ _
  have h2 : 256 * d + i < 10 * (n + 1) := by
    have := Nat.lt_mul_div_succ (256 * d + i) (by norm_num : 0 < 10); rw [hn]; linarith
  have h1' : (10 * n : ℝ) ≤ 256 * d + i := by exact_mod_cast h1
  have h2' : (256 * d + i + 1 : ℝ) ≤ 10 * (n + 1) := by exact_mod_cast h2
  constructor
  · rw [show 256 * ((d + t) / 10) = (256 * d + 256 * t) / 10 by ring, le_div_iff₀ (by norm_num)]
    linarith
  · rw [show 256 * ((d + t) / 10) = (256 * d + 256 * t) / 10 by ring, div_lt_iff₀ (by norm_num)]
    linarith

/-- `L g ≤ 1.8377 g` pointwise. -/
lemma Lg_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ d ∈ range 10, Kf ((d + t) / 10) * (wAt ⌊256 * ((d + t) / 10)⌋₊ : ℝ) ≤
      10 * ρc * wAt ⌊256 * t⌋₊ := by
  set i := ⌊256 * t⌋₊ with hi
  have hi1 : (i : ℝ) ≤ 256 * t := Nat.floor_le (by positivity)
  have hi2 : 256 * t < i + 1 := Nat.lt_floor_add_one _
  have hi256 : i < 256 := by
    have : (i : ℝ) < 256 := by linarith
    exact_mod_cast this
  set l := 256 * t - i with hl
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hl1' : 0 ≤ 1 - l := by linarith
  -- the check for this cell
  have hc := checkRho_eq_true
  unfold checkRho at hc
  rw [List.all_eq_true] at hc
  have hci := hc i (List.mem_range.2 hi256)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hci
  obtain ⟨⟨hmain, -⟩, -⟩ := hci
  set SL := ∑ d ∈ range 10, Kup (4 * (256 * d + i)) * (wAt ((256 * d + i) / 10) : ℤ) with hSL
  set SR := ∑ d ∈ range 10, Kup (4 * (256 * d + i) + 4) * (wAt ((256 * d + i) / 10) : ℤ) with hSR
  set SW := ∑ d ∈ range 10, (wAt ((256 * d + i) / 10) : ℤ) with hSW
  have hmainR : ((max SL SR : ℤ) : ℝ) + 45185090 * (SW : ℝ) ≤ 18377 * 10 ^ 9 * (wAt i : ℝ) := by
    exact_mod_cast hmain
  -- each digit
  have hdig : ∀ d ∈ range 10, Kf ((d + t) / 10) * (wAt ⌊256 * ((d + t) / 10)⌋₊ : ℝ) ≤
      ((1 - l) * ((Kup (4 * (256 * d + i)) : ℝ) / 10 ^ 12) +
        l * ((Kup (4 * (256 * d + i) + 4) : ℝ) / 10 ^ 12) + 45185090 / 10 ^ 12) *
          (wAt ((256 * d + i) / 10) : ℝ) := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [floor_cell ht0]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hu : ((d : ℝ) + t) / 10 = ((4 * (256 * d + i) : ℕ) + l * (4 : ℕ)) / 10240 := by
      rw [hl]; push_cast; ring
    rw [hu]
    refine (Kf_cell_le (n := 4 * (256 * d + i)) (s := 4) (by omega) hl0 hl1).trans ?_
    have : 2369 * (((4 : ℕ) : ℝ) / 10240) ^ 2 / 8 ≤ 45185090 / 10 ^ 12 := by norm_num
    linarith
  refine (Finset.sum_le_sum hdig).trans ?_
  have hS : (0 : ℝ) < 10 ^ 12 := by norm_num
  have hexp : ∑ d ∈ range 10, ((1 - l) * ((Kup (4 * (256 * d + i)) : ℝ) / 10 ^ 12) +
        l * ((Kup (4 * (256 * d + i) + 4) : ℝ) / 10 ^ 12) + 45185090 / 10 ^ 12) *
          (wAt ((256 * d + i) / 10) : ℝ) =
      ((1 - l) * (SL : ℝ) + l * (SR : ℝ) + 45185090 * (SW : ℝ)) / 10 ^ 12 := by
    rw [hSL, hSR, hSW]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hexp]
  have hmax : (1 - l) * (SL : ℝ) + l * (SR : ℝ) ≤ ((max SL SR : ℤ) : ℝ) := by
    have e1 : (SL : ℝ) ≤ ((max SL SR : ℤ) : ℝ) := by exact_mod_cast le_max_left SL SR
    have e2 : (SR : ℝ) ≤ ((max SL SR : ℤ) : ℝ) := by exact_mod_cast le_max_right SL SR
    nlinarith
  rw [div_le_iff₀ hS]
  have hρ : 10 * ρc * (wAt i : ℝ) * 10 ^ 12 = 18377 * 10 ^ 9 * (wAt i : ℝ) := by
    unfold ρc; ring
  rw [hρ]
  linarith

lemma wAt_bounds {k : ℕ} (hk : k < 256) : 1 ≤ wAt k ∧ wAt k ≤ 1050843 := by
  have hc := checkRho_eq_true
  unfold checkRho at hc
  rw [List.all_eq_true] at hc
  have hci := hc k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hci
  exact ⟨hci.1.2, hci.2⟩

lemma cell_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : ⌊256 * t⌋₊ < 256 := by
  have : (⌊256 * t⌋₊ : ℝ) ≤ 256 * t := Nat.floor_le (by positivity)
  have : (⌊256 * t⌋₊ : ℝ) < 256 := by linarith
  exact_mod_cast this

/-- `∑_z W_m(z,t) ≤ g(t) 1.8377^m`. -/
theorem Wsum_le_g (m : ℕ) : ∀ t : ℝ, 0 ≤ t → t < 1 → Wsum m t ≤ (wAt ⌊256 * t⌋₊ : ℝ) * ρc ^ m := by
  induction m with
  | zero =>
    intro t ht0 ht1
    simp only [Wsum, pow_zero, Finset.range_one, Finset.sum_singleton, Wt_zero, mul_one]
    exact_mod_cast (wAt_bounds (cell_lt ht0 ht1)).1
  | succ m ih =>
    intro t ht0 ht1
    rw [Wsum_succ]
    have hρ0 : 0 ≤ ρc := by unfold ρc; norm_num
    calc ∑ d ∈ range 10, Kf ((d + t) / 10) / 10 * Wsum m ((d + t) / 10)
        ≤ ∑ d ∈ range 10, Kf ((d + t) / 10) / 10 *
            ((wAt ⌊256 * ((d + t) / 10)⌋₊ : ℝ) * ρc ^ m) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_range] at hd
          have hd' : (d : ℝ) ≤ 9 := by exact_mod_cast (show d ≤ 9 by omega)
          have h := t_shift_mem (w := 1) (z₁ := d) (by simpa using hd) ht0 ht1
          simp only [pow_one] at h
          exact mul_le_mul_of_nonneg_left (ih _ h.1 h.2) (div_nonneg (Kf_nonneg _) (by norm_num))
      _ = ρc ^ m / 10 *
            ∑ d ∈ range 10, Kf ((d + t) / 10) * (wAt ⌊256 * ((d + t) / 10)⌋₊ : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
      _ ≤ ρc ^ m / 10 * (10 * ρc * wAt ⌊256 * t⌋₊) :=
          mul_le_mul_of_nonneg_left (Lg_le ht0 ht1) (by positivity)
      _ = (wAt ⌊256 * t⌋₊ : ℝ) * ρc ^ (m + 1) := by rw [pow_succ]; ring

/-- **Certificate 2.** -/
theorem certRho : CertRho 1050843 ρc := by
  intro m t ht0 ht1
  have hρ0 : 0 ≤ ρc := by unfold ρc; norm_num
  refine (Wsum_le_g m t ht0 ht1).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (wAt_bounds (cell_lt ht0 ht1)).2

end ZeroFreePowers
