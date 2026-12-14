import ZeroFreePowers.PatternCharSum
import ZeroFreePowers.Discrepancy

/-!
# The Fourier expansion along a sequence of exponents

The expansion of Section 2.2, for an arbitrary set `S` of endings modulo `10^j` (each `< 10^j`,
divisible by `2^j` and prime to 5) and an arbitrary sequence of exponents `n i ≥ j`:

* `TcountS j S n L`: the number of `i < L` with `2^(n i) mod 10^j ∈ S`;
* `TcountS_le`: `T ≤ L |S| / P + (1/P) ∑_{0 < k < P} |G_k| |Φ_k|`, with
  `G_k = ∑_{i<L} e(k n_i / P)` and `|Φ_k| = |∑_{x ∈ S} e(k dlog x / P)|` (`norm_PhiS_eq`);
* `norm_geom_le`: `|∑_{i<L} e(m i / P)| ≤ P/(2 (m mod P)) + P/(2 (P - m mod P))` when `P ∤ m`.
-/

namespace ZeroFreePowers

open Finset

/-- The endings admitted by the expansion. -/
def Admissible (j : ℕ) (S : Finset ℕ) : Prop := ∀ x ∈ S, x < 10 ^ j ∧ 2 ^ j ∣ x ∧ ¬ 5 ∣ x

/-- The residues modulo `P_j` whose powers end in `S`. -/
def phiSetS (j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (period j)).filter (fun r => 2 ^ (r + period j) % 10 ^ j ∈ S)

/-- The count along the sequence `n`. -/
def TcountS (j : ℕ) (S : Finset ℕ) (n : ℕ → ℕ) (L : ℕ) : ℕ :=
  ((range L).filter (fun i => 2 ^ n i % 10 ^ j ∈ S)).card

lemma two_pow_dlog_modS {j x : ℕ} (hj : 1 ≤ j) (hx : x < 10 ^ j ∧ 2 ^ j ∣ x ∧ ¬ 5 ∣ x) :
    2 ^ (dlog j x + period j) % 10 ^ j = x := by
  have hmod : 2 ^ (dlog j x + period j) ≡ x [MOD 10 ^ j] := by
    rw [show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; norm_num,
      ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow j j (by norm_num))]
    constructor
    · have e1 : 2 ^ (dlog j x + period j) ≡ 0 [MOD 2 ^ j] :=
        Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (by have := le_period j; omega))
      exact e1.trans (Nat.modEq_zero_iff_dvd.2 hx.2.1).symm
    · rw [pow_add]
      have hP : 2 ^ period j ≡ 1 [MOD 5 ^ j] := (two_pow_modEq_one_iff hj).2 dvd_rfl
      calc 2 ^ dlog j x * 2 ^ period j ≡ x * 1 [MOD 5 ^ j] := (dlog_spec hj hx.2.2).mul hP
        _ = x := mul_one x
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt hx.1]

lemma sum_phiSetS_eq {M : Type*} [AddCommMonoid M] {j : ℕ} {S : Finset ℕ} (hj : 1 ≤ j)
    (hS : Admissible j S) (f : ℕ → M) :
    ∑ r ∈ phiSetS j S, f r = ∑ x ∈ S, f (dlog j x) := by
  apply Finset.sum_nbij' (fun r => 2 ^ (r + period j) % 10 ^ j) (fun x => dlog j x)
  · intro r hr
    exact (Finset.mem_filter.1 hr).2
  · intro x hx
    simp only [phiSetS, Finset.mem_filter, Finset.mem_range]
    exact ⟨dlog_lt _ _, by rw [two_pow_dlog_modS hj (hS x hx)]; exact hx⟩
  · intro r hr
    exact dlog_two_pow_mod hj (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)
  · intro x hx
    exact two_pow_dlog_modS hj (hS x hx)
  · intro r hr
    rw [dlog_two_pow_mod hj (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]

lemma card_phiSetS {j : ℕ} {S : Finset ℕ} (hj : 1 ≤ j) (hS : Admissible j S) :
    (phiSetS j S).card = S.card := by
  rw [Finset.card_eq_sum_ones, sum_phiSetS_eq hj hS, ← Finset.card_eq_sum_ones]

/-- `Φ_k` for the endings `S`. -/
noncomputable def PhiS (j : ℕ) (S : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ r ∈ phiSetS j S, ex ((k * (period j - r) : ℕ) / period j)

/-- `G_k` along the sequence `n`. -/
noncomputable def GsumS (P : ℕ) (n : ℕ → ℕ) (L k : ℕ) : ℂ := ∑ i ∈ range L, ex ((k * n i : ℕ) / P)

lemma norm_PhiS_eq {j : ℕ} {S : Finset ℕ} (hj : 1 ≤ j) (hS : Admissible j S) (k : ℕ) :
    ‖PhiS j S k‖ = ‖∑ x ∈ S, ex ((k * dlog j x : ℕ) / period j)‖ := by
  unfold PhiS
  rw [← sum_phiSetS_eq hj hS (fun r => ex ((k * r : ℕ) / period j))]
  have : ∑ r ∈ phiSetS j S, ex ((k * (period j - r) : ℕ) / period j) =
      starRingEnd ℂ (∑ r ∈ phiSetS j S, ex ((k * r : ℕ) / period j)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    exact ex_mul_sub_div (period_pos j)
      (Finset.mem_range.1 (Finset.mem_filter.1 hr).1).le
  rw [this, Complex.norm_conj]

lemma norm_PhiS_le {j : ℕ} {S : Finset ℕ} (hj : 1 ≤ j) (hS : Admissible j S) (k : ℕ) :
    ‖PhiS j S k‖ ≤ S.card := by
  unfold PhiS
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex, card_phiSetS hj hS]

/-- **The Fourier expansion along a sequence.** -/
theorem TcountS_eq {j : ℕ} {S : Finset ℕ} {n : ℕ → ℕ} {L : ℕ} (hj : 1 ≤ j)
    (hn : ∀ i, j ≤ n i) :
    (TcountS j S n L : ℂ) =
      (1 / period j : ℂ) * ∑ k ∈ range (period j), GsumS (period j) n L k * PhiS j S k := by
  set P := period j with hP
  have hP0 : 0 < P := period_pos j
  have h1 : (TcountS j S n L : ℂ) = ∑ i ∈ range L, ∑ r ∈ phiSetS j S,
      (if n i % P = r then (1 : ℂ) else 0) := by
    unfold TcountS
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    have hmem : 2 ^ n i % 10 ^ j ∈ S ↔ n i % P ∈ phiSetS j S := by
      rw [two_pow_mod_eq_period hj (hn i)]
      simp only [phiSetS, Finset.mem_filter, Finset.mem_range, hP]
      exact ⟨fun h => ⟨Nat.mod_lt _ hP0, h⟩, fun h => h.2⟩
    by_cases h : 2 ^ n i % 10 ^ j ∈ S
    · rw [if_pos h, if_pos (hmem.1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hmem.2 h'))]
  rw [h1]
  have h2 : ∀ i r, r ∈ phiSetS j S → (if n i % P = r then (1 : ℂ) else 0) =
      (1 / P : ℂ) * ∑ k ∈ range P, ex ((k * n i : ℕ) / P) * ex ((k * (P - r) : ℕ) / P) := by
    intro i r hr
    rw [indicator_eq hP0 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← ex_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r hr => h2 i r hr))]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold GsumS PhiS
  rw [Finset.sum_mul_sum]

/-- **The Fourier bound along a sequence.** -/
theorem TcountS_le {j : ℕ} {S : Finset ℕ} {n : ℕ → ℕ} {L : ℕ} (hj : 1 ≤ j)
    (hS : Admissible j S) (hn : ∀ i, j ≤ n i) :
    (TcountS j S n L : ℝ) ≤ L * S.card / period j +
      1 / period j * ∑ k ∈ (range (period j)).erase 0,
        ‖GsumS (period j) n L k‖ * ‖PhiS j S k‖ := by
  set P := period j with hP
  have hP0 : 0 < P := period_pos j
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have heq := TcountS_eq (S := S) (L := L) hj hn
  rw [← hP, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hP0)] at heq
  have hG0 : GsumS P n L 0 = L := by simp [GsumS, ex_zero]
  have hΦ0 : PhiS j S 0 = S.card := by
    unfold PhiS
    simp [ex_zero, card_phiSetS hj hS]
  rw [hG0, hΦ0, mul_add] at heq
  set z := (1 / P : ℂ) * ∑ k ∈ (range P).erase 0, GsumS P n L k * PhiS j S k with hz
  have hre : (TcountS j S n L : ℝ) = L * S.card / P + z.re := by
    have := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.add_re] at this
    rw [this]
    congr 1
    rw [show (1 / P : ℂ) * (L * S.card) = ((L * S.card / P : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hzle : z.re ≤ (1 / P) * ∑ k ∈ (range P).erase 0, ‖GsumS P n L k‖ * ‖PhiS j S k‖ := by
    refine (Complex.re_le_norm z).trans ?_
    rw [hz, norm_mul]
    apply mul_le_mul (le_of_eq (by simp)) _ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => norm_mul _ _
  rw [hre]
  linarith

/-! ### The kernel along a progression -/

lemma norm_GsumS_prog (P A dd L k : ℕ) :
    ‖GsumS P (fun i => A + dd * i) L k‖ = ‖∑ i ∈ range L, ex ((k * dd * i : ℕ) / P)‖ := by
  unfold GsumS
  have : ∀ i, ex ((k * (A + dd * i) : ℕ) / P) = ex ((k * A : ℕ) / P) * ex ((k * dd * i : ℕ) / P) := by
    intro i
    rw [← ex_add]
    congr 1
    push_cast
    ring
  simp_rw [this, ← Finset.mul_sum]
  rw [norm_mul, norm_ex, one_mul]

/-- `|∑_{i<L} e(m i / P)| ≤ P/(2 (m mod P)) + P/(2 (P - m mod P))` when `P ∤ m`. -/
lemma norm_geom_le {P L m : ℕ} (hP : 0 < P) (hm : ¬ P ∣ m) :
    ‖∑ i ∈ range L, ex ((m * i : ℕ) / P)‖ ≤
      (P : ℝ) / (2 * (m % P : ℕ)) + (P : ℝ) / (2 * (P - m % P : ℕ)) := by
  set m' := m % P with hm'
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (fun h => hm (Nat.dvd_of_mod_eq_zero h))
  have hm'P : m' < P := Nat.mod_lt _ hP
  have hred : ∑ i ∈ range L, ex ((m * i : ℕ) / P) = Gsum P 0 L m' := by
    unfold Gsum
    apply Finset.sum_congr rfl
    intro i _
    rw [zero_add, mul_comm m i, mul_comm m' i]
    exact ex_mul_div_modEq hP (Nat.mod_modEq m P).symm
  rw [hred]
  have h1 : (0 : ℝ) ≤ (P : ℝ) / (2 * (m' : ℕ)) := by positivity
  have h2 : (0 : ℝ) ≤ (P : ℝ) / (2 * (P - m' : ℕ)) := by positivity
  by_cases hsmall : 2 * m' ≤ P
  · have := norm_Gsum_le (A := 0) (L := L) (Nat.one_le_iff_ne_zero.2 hm'0.ne') hsmall
    linarith
  · have hk : 2 * (P - m') ≤ P := by omega
    have := norm_Gsum_le (A := 0) (L := L) (k := P - m')
      (Nat.one_le_iff_ne_zero.2 (by omega)) hk
    rw [norm_Gsum_sym hP (by omega : m' ≤ P)] at this
    have e : ((P - m' : ℕ) : ℝ) = ((P - m' : ℕ) : ℝ) := rfl
    linarith

end ZeroFreePowers
