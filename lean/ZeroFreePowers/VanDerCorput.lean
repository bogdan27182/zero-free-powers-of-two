import ZeroFreePowers.Fejer

/-!
# The van der Corput inequality

For `f : ℕ → ℝ`, `S = ∑_{t<T} e(f t)` and `1 ≤ H`,
`‖S‖² ≤ (T + H) (T/H + M)` where `M` bounds the correlations
`C(m) = ∑_{t<T-m} e(f(t+m) - f t)` for `1 ≤ m < H` (`vdc`).
-/

namespace ZeroFreePowers

open Finset

/-- The correlation `C(m) = ∑_{t<T-m} e(f(t+m) - f(t))`. -/
noncomputable def corr (f : ℕ → ℝ) (T m : ℕ) : ℂ := ∑ t ∈ range (T - m), ex (f (t + m) - f t)

/-- The shifted copy: `e(f(r - h))` for `h ≤ r < T + h`, zero otherwise. -/
noncomputable def shiftA (f : ℕ → ℝ) (T r h : ℕ) : ℂ :=
  if h ≤ r ∧ r < T + h then ex (f (r - h)) else 0

lemma sum_shiftA (f : ℕ → ℝ) {T H h : ℕ} (hh : h < H) :
    ∑ r ∈ range (T + H), shiftA f T r h = ∑ t ∈ range T, ex (f t) := by
  unfold shiftA
  rw [← Finset.sum_filter]
  have hfil : (range (T + H)).filter (fun r => h ≤ r ∧ r < T + h) = Ico h (T + h) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfil, Finset.sum_Ico_eq_sum_range, show T + h - h = T by omega]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show h + t - h = t by omega]

lemma sum_shiftA_mul {f : ℕ → ℝ} {T H h h' : ℕ} (hh : h < H) (hh' : h' ≤ h) :
    ∑ r ∈ range (T + H), shiftA f T r h * starRingEnd ℂ (shiftA f T r h') =
      starRingEnd ℂ (corr f T (h - h')) := by
  unfold shiftA corr
  have e1 : ∀ r, (if h ≤ r ∧ r < T + h then ex (f (r - h)) else 0) *
      starRingEnd ℂ (if h' ≤ r ∧ r < T + h' then ex (f (r - h')) else 0) =
      if h ≤ r ∧ r < T + h' then ex (f (r - h)) * starRingEnd ℂ (ex (f (r - h'))) else 0 := by
    intro r
    by_cases h1 : h ≤ r ∧ r < T + h
    · by_cases h2 : h' ≤ r ∧ r < T + h'
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2.2⟩]
      · rw [if_pos h1, if_neg h2, map_zero, mul_zero, if_neg]
        omega
    · rw [if_neg h1, zero_mul, if_neg]
      omega
  simp_rw [e1]
  rw [← Finset.sum_filter]
  have hfil : (range (T + H)).filter (fun r => h ≤ r ∧ r < T + h') = Ico h (T + h') := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfil, Finset.sum_Ico_eq_sum_range, show T + h' - h = T - (h - h') by omega, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [show h + t - h = t by omega, show h + t - h' = t + (h - h') by omega, ← ex_neg, ← ex_neg,
    ← ex_add]
  ring_nf

lemma corr_zero (f : ℕ → ℝ) (T : ℕ) : corr f T 0 = T := by
  simp [corr, ex_zero]

/-- **The van der Corput inequality.** -/
theorem vdc (f : ℕ → ℝ) (T H : ℕ) (hH : 1 ≤ H) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ m, 1 ≤ m → m < H → ‖corr f T m‖ ≤ M) :
    ‖∑ t ∈ range T, ex (f t)‖ ^ 2 ≤ (T + H) * (T / H + M) := by
  set S := ∑ t ∈ range T, ex (f t) with hS
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  -- `H S = ∑_r ∑_h A(r, h)`
  have hHS : (H : ℂ) * S = ∑ r ∈ range (T + H), ∑ h ∈ range H, shiftA f T r h := by
    rw [Finset.sum_comm]
    rw [show (H : ℂ) * S = ∑ h ∈ range H, S by rw [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]]
    exact Finset.sum_congr rfl fun h hh => (sum_shiftA f (Finset.mem_range.1 hh)).symm
  -- Cauchy–Schwarz
  have hCS : ‖(H : ℂ) * S‖ ^ 2 ≤
      (T + H) * ∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 := by
    rw [hHS]
    calc ‖∑ r ∈ range (T + H), ∑ h ∈ range H, shiftA f T r h‖ ^ 2
        ≤ (∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (range (T + H)).card * ∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (T + H) * ∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 := by
          rw [Finset.card_range]; push_cast; ring
  -- expanding the squares
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set G : ℕ → ℕ → ℂ := fun h h' =>
    ∑ r ∈ range (T + H), shiftA f T r h * starRingEnd ℂ (shiftA f T r h') with hG
  have hexp : ((∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ range H, ∑ h' ∈ range H, G h h' := by
    push_cast
    simp_rw [← Complex.ofReal_pow, hsq, map_sum, Finset.sum_mul, Finset.mul_sum, hG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
  have hGbound : ∀ h ∈ range H, ∀ h' ∈ range H, ‖G h h'‖ ≤ if h = h' then (T : ℝ) else M := by
    intro h hh h' hh'
    rw [Finset.mem_range] at hh hh'
    rcases lt_trichotomy h' h with hlt | heq | hgt
    · rw [if_neg (by omega)]
      simp only [hG]
      rw [sum_shiftA_mul hh hlt.le, Complex.norm_conj]
      exact hM (h - h') (by omega) (by omega)
    · subst heq
      rw [if_pos rfl]
      simp only [hG]
      rw [sum_shiftA_mul hh le_rfl, Complex.norm_conj, Nat.sub_self, corr_zero]
      simp
    · have hconj : G h h' = starRingEnd ℂ (G h' h) := by
        rw [hG, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [if_neg (by omega), hconj, Complex.norm_conj]
      simp only [hG]
      rw [sum_shiftA_mul hh' hgt.le, Complex.norm_conj]
      exact hM (h' - h) (by omega) (by omega)
  have hsumG : ‖∑ h ∈ range H, ∑ h' ∈ range H, G h h'‖ ≤ H * T + H * H * M := by
    calc ‖∑ h ∈ range H, ∑ h' ∈ range H, G h h'‖
        ≤ ∑ h ∈ range H, ∑ h' ∈ range H, (if h = h' then (T : ℝ) else M) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' hh' => hGbound h hh h' hh'))
      _ = ∑ h ∈ range H, ((T : ℝ) + ((range H).erase h).card * M) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [← Finset.add_sum_erase _ _ hh, if_pos rfl]
          congr 1
          rw [Finset.sum_congr rfl (fun h' hh' => if_neg (Finset.ne_of_mem_erase hh').symm),
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ range H, ((T : ℝ) + H * M) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have : (((range H).erase h).card : ℝ) ≤ H := by
            exact_mod_cast (Finset.card_erase_le).trans (by simp)
          nlinarith
      _ = H * T + H * H * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hreal : ∑ r ∈ range (T + H), ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 ≤ H * T + H * H * M := by
    have h1 := congrArg Complex.re hexp
    rw [Complex.ofReal_re] at h1
    rw [h1]
    exact (Complex.re_le_norm _).trans hsumG
  have hfin : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (T + H) * (H * T + H * H * M) := by
    have := hCS
    rw [norm_mul, mul_pow, Complex.norm_natCast] at this
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (T + H) * ∑ r ∈ range (T + H),
          ‖∑ h ∈ range H, shiftA f T r h‖ ^ 2 := this
      _ ≤ (T + H) * (H * T + H * H * M) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
  have e : (T + H : ℝ) * (H * T + H * H * M) = (H : ℝ) ^ 2 * ((T + H) * (T / H + M)) := by
    field_simp
  rw [e] at hfin
  exact le_of_mul_le_mul_left hfin (by positivity)

end ZeroFreePowers
