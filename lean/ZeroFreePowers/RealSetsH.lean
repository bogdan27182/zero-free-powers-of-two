import ZeroFreePowers.RealSets
import HCompute

/-!
# Section 7: exceptional real multipliers — the upper bound for `H`

`H` is the set of `t > 0` for which the whole decimal expansion of `t 2^n`, fractional digits
included, omits zero for infinitely many `n`. Fractional digits are `⌊x 10^j⌋ mod 10`, which is the
expansion ending in zeros at terminating numbers.

Two hits `n < n + k` with `12500 ∣ k` give `M = 2^k ≡ 109376 (mod 10^6)`, and the fractional parts
`x` of `t 2^n` and `M x` of `t 2^(n+k)` both have zero-free digits. The first `j` digits of `x`
then lie in a set counted by `∑_{c < M} f_j(c)`, and the six-digit certificate
`29349 f_6 ≤ 237870 f_5` (`HCompute.hCheck`) gives `f_j ≤ C R^j` with `R = 237870/29349`.
-/

namespace ZeroFreePowers

open Finset MeasureTheory Filter Topology HCompute

/-! ### The counts `f_j(c)` -/

/-- `f_j(c)`: zero-free `j`-digit words `w` with `(M w + c) mod 10^j` a zero-free `j`-digit
word. -/
def fcount (M j c : ℕ) : ℕ :=
  ((zfw j).filter fun w => ZeroFreeWord j ((M * w + c) % 10 ^ j)).card

lemma fcount_congr {M M' j c c' : ℕ} (hMM : M ≡ M' [MOD 10 ^ j]) (hc : c ≡ c' [MOD 10 ^ j]) :
    fcount M j c = fcount M' j c' := by
  unfold fcount
  congr 1
  apply Finset.filter_congr
  intro w _
  have h : M * w + c ≡ M' * w + c' [MOD 10 ^ j] := (hMM.mul_right w).add hc
  unfold Nat.ModEq at h
  rw [h]

lemma fcount_le (M j c : ℕ) : fcount M j c ≤ 9 ^ j := by
  unfold fcount
  calc _ ≤ (zfw j).card := Finset.card_filter_le _ _
    _ = 9 ^ j := card_zfw j

/-- The recursion by the units digit. -/
lemma fcount_succ (M j c : ℕ) :
    fcount M (j + 1) c = ∑ d ∈ (Icc 1 9 : Finset ℕ),
      if (M * d + c) % 10 = 0 then 0 else fcount M j ((M * d + c) / 10) := by
  have key : ∀ d v, ZeroFreeWord (j + 1) ((M * (d + 10 * v) + c) % 10 ^ (j + 1)) ↔
      (M * d + c) % 10 ≠ 0 ∧ ZeroFreeWord j ((M * v + (M * d + c) / 10) % 10 ^ j) := by
    intro d v
    have e : M * (d + 10 * v) + c = (M * d + c) + 10 * (M * v) := by ring
    rw [zeroFreeWord_succ, e, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero j)),
      Nat.add_mul_mod_self_left, pow_succ', Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 10), add_comm ((M * d + c) / 10)]
  unfold fcount
  rw [Finset.card_filter, sum_zfw_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [key d]
  by_cases hx : (M * d + c) % 10 = 0
  · simp [hx]
  · simp only [hx, if_false, ne_eq, not_false_eq_true, true_and]
    rw [Finset.card_filter]

/-! ### The table and the certificate -/

lemma hTab_spec : ∀ j c, c < 10 ^ j → (hTab j).getD c 0 = fcount hM j c
  | 0, c, hc => by
    have : c = 0 := by simpa using hc
    subst this
    decide
  | j + 1, c, hc => by
    have h1 : (hTab (j + 1)).getD c 0 = hStep (hTab j) (10 ^ j) c := by
      simp [hTab, Array.getD_eq_getD_getElem?, hc]
    rw [h1, fcount_succ, sum_Icc_one_nine]
    have ht : ∀ d, hTerm (hTab j) (10 ^ j) c d =
        if (hM * d + c) % 10 = 0 then 0 else fcount hM j ((hM * d + c) / 10) := by
      intro d
      unfold hTerm
      split_ifs with h
      · rfl
      · rw [hTab_spec j _ (Nat.mod_lt _ (by positivity))]
        exact fcount_congr (Nat.ModEq.refl _) (Nat.mod_modEq _ _)
    unfold hStep
    simp only [ht]

/-- The certificate transfers to every `M ≡ 109376 (mod 10^6)`. -/
theorem hcert_of (h : hCheck () = true) {M : ℕ} (hM6 : M ≡ hM [MOD 10 ^ 6]) (c : ℕ) :
    29349 * fcount M 6 c ≤ 237870 * fcount M 5 c := by
  simp only [hCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hc6 : c % 10 ^ 6 < 10 ^ 6 := Nat.mod_lt _ (by positivity)
  have hc := h (c % 10 ^ 6) hc6
  rw [hTab_spec 6 _ hc6, hTab_spec 5 _ (Nat.mod_lt _ (by positivity))] at hc
  have hM5 : M ≡ hM [MOD 10 ^ 5] := Nat.ModEq.of_dvd (pow_dvd_pow 10 (by norm_num)) hM6
  rw [fcount_congr hM6 (Nat.mod_modEq c _).symm, fcount_congr hM5 (c' := c % 10 ^ 6 % 10 ^ 5)]
  · exact hc
  · unfold Nat.ModEq
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by norm_num : 5 ≤ 6))]

/-- Positivity of the recursion propagates the ratio bound to all `j ≥ 5`. -/
theorem fcount_ratio {M : ℕ} (h6 : ∀ c, 29349 * fcount M 6 c ≤ 237870 * fcount M 5 c) :
    ∀ i c, 29349 * fcount M (i + 6) c ≤ 237870 * fcount M (i + 5) c := by
  intro i
  induction i with
  | zero => simpa using h6
  | succ i ih =>
    intro c
    rw [show i + 1 + 6 = (i + 6) + 1 by ring, show i + 1 + 5 = (i + 5) + 1 by ring,
      fcount_succ, fcount_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · simp
    · exact ih _

/-- `R = 237870/29349 = 8.1048…`. -/
noncomputable def RH : ℝ := 237870 / 29349

lemma RH_pos : 0 < RH := by unfold RH; norm_num
lemma one_lt_RH : 1 < RH := by unfold RH; norm_num
lemma RH_lt_nine : RH < 9 := by unfold RH; norm_num

/-- `f_j(c) ≤ (9/R)^5 R^j` for all `j` and `c`. -/
theorem fcount_le_real {M : ℕ} (h6 : ∀ c, 29349 * fcount M 6 c ≤ 237870 * fcount M 5 c)
    (j c : ℕ) : (fcount M j c : ℝ) ≤ (9 / RH) ^ 5 * RH ^ j := by
  have hR := RH_pos
  have h9R : 1 ≤ 9 / RH := by rw [le_div_iff₀ hR]; linarith [RH_lt_nine]
  rcases lt_or_ge j 5 with hj | hj
  · calc (fcount M j c : ℝ) ≤ 9 ^ j := by exact_mod_cast fcount_le M j c
      _ = (9 / RH) ^ j * RH ^ j := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ (9 / RH) ^ 5 * RH ^ j := by
          gcongr
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hrat := fcount_ratio h6
    have step : ∀ i c, (fcount M (i + 5) c : ℝ) ≤ 9 ^ 5 * RH ^ i := by
      intro i
      induction i with
      | zero =>
        intro c
        rw [Nat.zero_add, pow_zero, mul_one]
        exact_mod_cast fcount_le M 5 c
      | succ i ih =>
        intro c
        have h1 : (29349 : ℝ) * fcount M (i + 6) c ≤ 237870 * fcount M (i + 5) c := by
          exact_mod_cast hrat i c
        have h2 : (fcount M (i + 1 + 5) c : ℝ) ≤ RH * fcount M (i + 5) c := by
          rw [show i + 1 + 5 = i + 6 by ring]
          unfold RH
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
          linarith
        calc (fcount M (i + 1 + 5) c : ℝ) ≤ RH * fcount M (i + 5) c := h2
          _ ≤ RH * (9 ^ 5 * RH ^ i) := mul_le_mul_of_nonneg_left (ih c) hR.le
          _ = 9 ^ 5 * RH ^ (i + 1) := by ring
    calc (fcount M (i + 5) c : ℝ) ≤ 9 ^ 5 * RH ^ i := step i c
      _ = (9 / RH) ^ 5 * RH ^ (i + 5) := by
          rw [div_pow, pow_add]; field_simp

/-! ### The prefix sets -/

/-- Zero-free `j`-digit prefixes `w` admitting a carry `c < M` with `(M w + c) mod 10^j`
zero-free. -/
noncomputable def Aset (M j : ℕ) : Finset ℕ := by
  classical exact (zfw j).filter fun w => ∃ c < M, ZeroFreeWord j ((M * w + c) % 10 ^ j)

lemma mem_Aset {M j w : ℕ} :
    w ∈ Aset M j ↔ ZeroFreeWord j w ∧ ∃ c < M, ZeroFreeWord j ((M * w + c) % 10 ^ j) := by
  unfold Aset
  rw [Finset.mem_filter, mem_zfw]

lemma card_Aset_le (M j : ℕ) : (Aset M j).card ≤ ∑ c ∈ range M, fcount M j c := by
  have hsub : Aset M j ⊆ (range M).biUnion fun c =>
      (zfw j).filter fun w => ZeroFreeWord j ((M * w + c) % 10 ^ j) := by
    intro w hw
    obtain ⟨hz, c, hc, hc'⟩ := mem_Aset.1 hw
    rw [Finset.mem_biUnion]
    exact ⟨c, Finset.mem_range.2 hc, Finset.mem_filter.2 ⟨mem_zfw.2 hz, hc'⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! ### Fractional digits -/

/-- All fractional digits `⌊x 10^j⌋ mod 10`, `j ≥ 1`, are nonzero. -/
def FracZF (x : ℝ) : Prop := ∀ j ≥ 1, ⌊x * 10 ^ j⌋₊ % 10 ≠ 0

/-- `H`: the `t > 0` for which `t 2^n` has no zero digit, integer and fractional digits alike,
for infinitely many `n`. -/
def setH : Set ℝ :=
  {t | 0 < t ∧ ∀ N, ∃ n ≥ N, NoZeroDigit (vn t n) ∧ FracZF (t * 2 ^ n)}

lemma floor_div_ten_pow {x : ℝ} {i j : ℕ} (hij : i ≤ j) :
    ⌊x * 10 ^ j⌋₊ / 10 ^ i = ⌊x * 10 ^ (j - i)⌋₊ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, ← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

lemma zeroFreeWord_of_fracZF {x : ℝ} (hF : FracZF x) (j : ℕ) :
    ZeroFreeWord j (⌊x * 10 ^ j⌋₊ % 10 ^ j) := by
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
  rw [digit_mod_pow hi]
  unfold digit
  rw [floor_div_ten_pow hi.le]
  exact hF (j - i) (by omega)

lemma floor_natCast_mul {y : ℝ} (hy : 0 ≤ y) {M : ℕ} (hM0 : 0 < M) :
    ∃ c < M, ⌊(M : ℝ) * y⌋₊ = M * ⌊y⌋₊ + c := by
  have hθ : 0 ≤ y - ⌊y⌋₊ := sub_nonneg.2 (Nat.floor_le hy)
  refine ⟨⌊(M : ℝ) * (y - ⌊y⌋₊)⌋₊, ?_, ?_⟩
  · rw [Nat.floor_lt (mul_nonneg (by positivity) hθ)]
    have := Nat.lt_floor_add_one y
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
    nlinarith
  · have e : (M : ℝ) * y = (M : ℝ) * (y - ⌊y⌋₊) + ((M * ⌊y⌋₊ : ℕ) : ℝ) := by push_cast; ring
    rw [e, Nat.floor_add_natCast (mul_nonneg (by positivity) hθ)]
    ring

/-! ### One pair of hit exponents -/

/-- The `t ∈ (0, B]` for which `t 2^n` and `t 2^(n+k)` have zero-free fractional digits. -/
def Hnk (n k B : ℕ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ B ∧ FracZF (t * 2 ^ n) ∧ FracZF (t * 2 ^ (n + k))}

lemma one_div_ten_pow_rpow (j : ℕ) (s : ℝ) :
    ((1 / 10 : ℝ) ^ j) ^ s = (((10 : ℝ) ^ s) ^ j)⁻¹ := by
  rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (10 : ℝ) j,
    ← Real.rpow_natCast ((10 : ℝ) ^ s) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

theorem dimH_Hnk_le {n k B : ℕ} (hB : 1 ≤ B)
    (h6 : ∀ c, 29349 * fcount (2 ^ k) 6 c ≤ 237870 * fcount (2 ^ k) 5 c) :
    dimH (Hnk n k B) ≤ ENNReal.ofReal (Real.logb 10 RH) := by
  set M := 2 ^ k with hMdef
  have hM0 : 0 < M := by positivity
  have hR := RH_pos
  have hα : 0 ≤ Real.logb 10 RH := Real.logb_nonneg (by norm_num) one_lt_RH.le
  refine dimH_le_of_cover hα (fun j v => (v : ℝ) / (2 ^ n * 10 ^ j))
    (fun j => (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) ^ j)
    (fun j => (range (B * 2 ^ n * 10 ^ j + 1)).filter fun v => v % 10 ^ j ∈ Aset M j)
    ?_ ?_ ?_ ?_
  · exact fun a b hab => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) (by positivity)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num)).const_mul ((1 / 2 : ℝ) ^ n)
  · intro t ht N
    obtain ⟨ht0, htB, hF1, hF2⟩ := ht
    set y := t * 2 ^ n * 10 ^ N with hy
    have hy0 : 0 ≤ y := by positivity
    refine ⟨N, le_rfl, ⌊y⌋₊, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.floor_le_of_le ?_), ?_⟩
      · push_cast
        rw [hy]
        gcongr
      · rw [mem_Aset]
        refine ⟨zeroFreeWord_of_fracZF hF1 N, ?_⟩
        obtain ⟨c, hc, hcu⟩ := floor_natCast_mul hy0 hM0
        refine ⟨c, hc, ?_⟩
        have hu := zeroFreeWord_of_fracZF hF2 N
        have e : t * 2 ^ (n + k) * 10 ^ N = (M : ℝ) * y := by
          rw [hy, hMdef, pow_add]; push_cast; ring
        rw [e, hcu] at hu
        have hmod : M * ⌊y⌋₊ + c ≡ M * (⌊y⌋₊ % 10 ^ N) + c [MOD 10 ^ N] :=
          (((Nat.mod_modEq _ _).symm.mul_left M).add_right c)
        unfold Nat.ModEq at hmod
        rwa [hmod] at hu
    · have h2 : (0 : ℝ) < 2 ^ n * 10 ^ N := by positivity
      have h1 := Nat.floor_le hy0
      have h3 := Nat.lt_floor_add_one y
      have e : (1 / 2 : ℝ) ^ n * (1 / 10) ^ N = 1 / (2 ^ n * 10 ^ N) := by
        rw [one_div_pow, one_div_pow, one_div_mul_one_div]
      constructor
      · rw [div_le_iff₀ h2]
        calc (⌊y⌋₊ : ℝ) ≤ y := h1
          _ = t * (2 ^ n * 10 ^ N) := by rw [hy]; ring
      · rw [e, ← add_div, le_div_iff₀ h2]
        calc t * (2 ^ n * 10 ^ N) = y := by rw [hy]; ring
          _ ≤ ⌊y⌋₊ + 1 := h3.le
  · intro s hs
    have hs0 : 0 ≤ s := hα.trans hs.le
    have hr : RH / 10 ^ s < 1 := by
      rw [div_lt_one (by positivity)]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) hR).1 hs
    set C : ℝ := ((B * 2 ^ n + 1 : ℕ) : ℝ) * (M * (9 / RH) ^ 5) * ((1 / 2 : ℝ) ^ n) ^ s
    refine cover_sum_ne_top (fun j => by positivity) hs0 (fun j => C * (RH / 10 ^ s) ^ j)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left _) fun j => ?_
    -- the count of `K j`
    have hK : ((range (B * 2 ^ n * 10 ^ j + 1)).filter fun v => v % 10 ^ j ∈ Aset M j).card ≤
        (B * 2 ^ n + 1) * (Aset M j).card := by
      rw [← Finset.card_range (B * 2 ^ n + 1), ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun v => (v / 10 ^ j, v % 10 ^ j)) ?_ ?_
      · intro v hv
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
          Finset.mem_coe]
        refine ⟨?_, hv.2⟩
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have : B * 2 ^ n * 10 ^ j + 1 ≤ (B * 2 ^ n + 1) * 10 ^ j := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by norm_num)) _
        omega
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        rw [← Nat.div_add_mod a (10 ^ j), ← Nat.div_add_mod b (10 ^ j), hab.1, hab.2]
    have hA : ((Aset M j).card : ℝ) ≤ M * ((9 / RH) ^ 5 * RH ^ j) := by
      calc ((Aset M j).card : ℝ) ≤ ∑ c ∈ range M, (fcount M j c : ℝ) := by
            exact_mod_cast card_Aset_le M j
        _ ≤ ∑ c ∈ range M, (9 / RH) ^ 5 * RH ^ j :=
            Finset.sum_le_sum fun c _ => fcount_le_real h6 j c
        _ = M * ((9 / RH) ^ 5 * RH ^ j) := by rw [Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
    have hKr : (((range (B * 2 ^ n * 10 ^ j + 1)).filter fun v => v % 10 ^ j ∈ Aset M j).card
        : ℝ) ≤ ((B * 2 ^ n + 1 : ℕ) : ℝ) * (M * ((9 / RH) ^ 5 * RH ^ j)) := by
      calc _ ≤ (((B * 2 ^ n + 1) * (Aset M j).card : ℕ) : ℝ) := by exact_mod_cast hK
        _ = ((B * 2 ^ n + 1 : ℕ) : ℝ) * ((Aset M j).card : ℝ) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
    calc _ ≤ ((B * 2 ^ n + 1 : ℕ) : ℝ) * (M * ((9 / RH) ^ 5 * RH ^ j)) *
          ((1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) ^ j) ^ s :=
          mul_le_mul_of_nonneg_right hKr (by positivity)
      _ = C * (RH ^ j * ((1 / 10 : ℝ) ^ j) ^ s) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ = C * (RH / 10 ^ s) ^ j := by
          rw [one_div_ten_pow_rpow, div_pow, div_eq_mul_inv]

/-! ### The union over pairs of hits -/

lemma two_pow_modEq_hM {k : ℕ} (hk : 12500 ∣ k) (hk0 : 0 < k) : 2 ^ k ≡ hM [MOD 10 ^ 6] := by
  obtain ⟨m, rfl⟩ := hk
  have h5 : 2 ^ (12500 * m) ≡ 109376 [MOD 15625] := by
    have h1 : 2 ^ 12500 ≡ 1 [MOD 15625] := by decide +kernel
    calc 2 ^ (12500 * m) = (2 ^ 12500) ^ m := pow_mul _ _ _
      _ ≡ 1 ^ m [MOD 15625] := h1.pow m
      _ = 1 := one_pow m
      _ ≡ 109376 [MOD 15625] := by decide
  have h2 : 2 ^ (12500 * m) ≡ 109376 [MOD 2 ^ 6] := by
    have hdvd : 2 ^ 6 ∣ 2 ^ (12500 * m) := pow_dvd_pow 2 (by omega)
    exact (Nat.modEq_zero_iff_dvd.2 hdvd).trans (by decide)
  have := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15625 (2 ^ 6))).1 ⟨h5, h2⟩
  exact this

/-- **Theorem 7.1, upper bound for `H`:** `dim_H H ≤ log₁₀(237870/29349) = 0.908746…`, given the
six-digit certificate. -/
theorem dimH_setH_le_of (h : hCheck () = true) :
    dimH setH ≤ ENNReal.ofReal (Real.logb 10 RH) := by
  have hsub : setH ⊆ ⋃ p : ℕ × ℕ × ℕ, Hnk p.1 (12500 * (p.2.1 + 1)) (p.2.2 + 1) := by
    intro t ht
    obtain ⟨ht0, hinf⟩ := ht
    set S : Set ℕ := {n | NoZeroDigit (vn t n) ∧ FracZF (t * 2 ^ n)} with hS
    have hSinf : S.Infinite := by
      apply Set.infinite_of_not_bddAbove
      rw [not_bddAbove_iff]
      intro a
      obtain ⟨n, hn, hn'⟩ := hinf (a + 1)
      exact ⟨n, hn', by omega⟩
    obtain ⟨x, hx, y, hy, hxy, hmod⟩ := hSinf.exists_ne_map_eq_of_mapsTo
      (f := fun n => n % 12500) (t := Set.Iio 12500)
      (fun n _ => Set.mem_Iio.2 (Nat.mod_lt _ (by norm_num))) (Set.finite_Iio _)
    obtain ⟨B, hB⟩ := exists_nat_ge t
    -- order the two hits
    have key : ∀ a b, a ∈ S → b ∈ S → a < b → a % 12500 = b % 12500 →
        t ∈ ⋃ p : ℕ × ℕ × ℕ, Hnk p.1 (12500 * (p.2.1 + 1)) (p.2.2 + 1) := by
      intro a b ha hb hab hab'
      have hdvd : 12500 ∣ b - a := by
        apply Nat.dvd_of_mod_eq_zero
        exact Nat.sub_mod_eq_zero_of_mod_eq hab'.symm
      obtain ⟨m, hm⟩ := hdvd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at hm; omega
        · exact h0
      refine Set.mem_iUnion.2 ⟨(a, m - 1, B), ht0, by push_cast; linarith, ha.2, ?_⟩
      have hb' : a + 12500 * (m - 1 + 1) = b := by
        rw [Nat.sub_add_cancel hm1, ← hm]; omega
      simp only
      rw [hb']
      exact hb.2
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact key x y hx hy hlt hmod
    · exact key y x hy hx hlt hmod.symm
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun p => ?_
  have hk0 : 0 < 12500 * (p.2.1 + 1) := by positivity
  exact dimH_Hnk_le (by omega) (hcert_of h (two_pow_modEq_hM (dvd_mul_right _ _) hk0))

end ZeroFreePowers
