import ZeroFreePowers.PatternAffine

/-!
# Proposition 2.3 with prescribed zeros

For a pattern `p` with `p 0 = false`, `j = 2s`, `s = d + r`, `r ≥ 1`:
`|∑_{x ∈ 𝒮_j(p)} e(5^d k' dlog x / P_j)| ≤ 5^s F ∑_{w < 10^d, 5^d ∣ w} W_d(w, 0) M*_r(u, c_w, w/10^d)`,
where `F ≥ max_v f_d(v)` for the pattern `psh p r`, the weights follow the reflected pattern
`q i = p (2s - 1 - i)` of the upper half, and `M*` takes its words along `p` and its weights along
`psh q d` (`charSumP_le`). The proof is that of Proposition 2.3, word for word.
-/

namespace ZeroFreePowers

open Finset

lemma WtP_congr {q q' : ℕ → Bool} {m : ℕ} (h : ∀ i < m, q i = q' i) (z : ℕ) (t : ℝ) :
    WtP q m z t = WtP q' m z t := by
  unfold WtP
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]

lemma sum_filter_dvd_eq' {s A : ℕ} (T : Finset ℕ) (g : ℕ → ℂ) :
    ∑ v ∈ T.filter (fun v => 2 ^ s ∣ A + 5 ^ s * v), g v =
      (1 / 2 ^ s : ℂ) * ∑ m ∈ range (2 ^ s), ∑ v ∈ T,
        ex ((m * (A + 5 ^ s * v) : ℕ) / (2 ^ s : ℕ)) * g v := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, sum_ex_orth (by positivity)]
  split_ifs
  · push_cast; field_simp
  · simp

lemma norm_sum_freqP (p' q : ℕ → Bool) (s h : ℕ) (hq : ∀ i < s, q i = p' (s - 1 - i)) :
    ‖∑ v ∈ pw p' s, ex ((h * v : ℕ) / 10 ^ s)‖ = 10 ^ s * WtP q s (h % 10 ^ s) 0 := by
  rw [WtP_congr hq, ← norm_sum_pw]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have := ex_mul_div_modEq (k := v) (P := 10 ^ s) (pow_pos (by norm_num) s)
    (Nat.mod_modEq h (10 ^ s)).symm
  rw [mul_comm h v]
  push_cast at this ⊢
  rw [this]
  congr 1
  ring

lemma sum_freq_le_gen {d r c ab : ℕ} (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) :
    ∑ m ∈ range (2 ^ (d + r)),
        f ((m * 5 ^ (2 * (d + r)) + c * 4 ^ (d + r) * ab * 5 ^ d) % 10 ^ (d + r)) ≤
      ∑ h ∈ (range (10 ^ (d + r))).filter
        (fun h => h ≡ c * 4 ^ (d + r) * ab * 5 ^ d [MOD 5 ^ (d + r)]), f h := by
  set s := d + r
  set g := fun m => (m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d) % 10 ^ s with hg
  have h10 : (10 : ℕ) ^ s = 2 ^ s * 5 ^ s := by rw [← mul_pow]; norm_num
  have hinj : Set.InjOn g ↑(range (2 ^ s)) := by
    intro m hm m' hm' h
    simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
    have h2 : m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d ≡
        m' * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d [MOD 2 ^ s] := by
      have : m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d ≡
          m' * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d [MOD 10 ^ s] := h
      rw [h10] at this
      exact Nat.ModEq.of_mul_right _ this
    have h3 := Nat.ModEq.add_right_cancel' _ h2
    have h4 : m ≡ m' [MOD 2 ^ s] :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow _ _ (by norm_num)) h3
    unfold Nat.ModEq at h4
    rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at h4
  rw [← Finset.sum_image (g := g) (f := f) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h hh
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hh
    simp only [Finset.mem_filter, Finset.mem_range, hg]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have e1 : (m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d) % 10 ^ s ≡
        m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d [MOD 5 ^ s] := by
      rw [h10]; exact (Nat.mod_modEq _ _).of_mul_left _
    refine e1.trans ?_
    have e2 : m * 5 ^ (2 * s) ≡ 0 [MOD 5 ^ s] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) m)
    simpa using e2.add_right (c * 4 ^ s * ab * 5 ^ d)
  · intro h _ _
    exact hf h

lemma sum_split_freq_leP (q : ℕ → Bool) {d r γ a₁ ι g₀ : ℕ} (hι : 2 ^ d * ι ≡ 1 [MOD 5 ^ r])
    (hγ : γ * a₁ ≡ g₀ [MOD 5 ^ r]) :
    ∑ h ∈ (range (10 ^ (d + r))).filter (fun h => h ≡ γ * 5 ^ d [MOD 5 ^ (d + r)]),
        WtP q (d + r) h 0 ≤
      ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), WtP q d w 0 *
        ∑ z ∈ (range (10 ^ r)).filter (fun z => (z + ι * (w / 5 ^ d)) * a₁ ≡ ι * g₀ [MOD 5 ^ r]),
          WtP (psh q d) r z ((w : ℝ) / 10 ^ d) := by
  rw [Finset.sum_filter, sum_range_ten_pow_add, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro w _
  rw [Finset.mul_sum, Finset.sum_filter]
  split_ifs with hw
  · apply Finset.sum_le_sum
    intro z _
    rw [WtP_add, add_zero]
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso
      apply h2
      obtain ⟨w', rfl⟩ := hw
      rw [Nat.mul_div_cancel_left _ (by positivity)]
      have e1 : 5 ^ d * (w' + 2 ^ d * z) ≡ 5 ^ d * γ [MOD 5 ^ d * 5 ^ r] := by
        rw [← pow_add]
        have : 5 ^ d * (w' + 2 ^ d * z) = 5 ^ d * w' + 10 ^ d * z := by
          rw [show (10 : ℕ) ^ d = 2 ^ d * 5 ^ d by rw [← mul_pow]; norm_num]; ring
        rw [this, mul_comm (5 ^ d) γ]
        exact h1
      have e2 := Nat.ModEq.mul_left_cancel' (by positivity) e1
      have e3 : ι * w' + z ≡ ι * γ [MOD 5 ^ r] := by
        have := e2.mul_left ι
        calc ι * w' + z = ι * w' + 1 * z := by ring
          _ ≡ ι * w' + (2 ^ d * ι) * z [MOD 5 ^ r] := (hι.mul_right z).symm.add_left _
          _ = ι * (w' + 2 ^ d * z) := by ring
          _ ≡ ι * γ [MOD 5 ^ r] := this
      calc (z + ι * w') * a₁ = (ι * w' + z) * a₁ := by ring
        _ ≡ (ι * γ) * a₁ [MOD 5 ^ r] := e3.mul_right _
        _ = ι * (γ * a₁) := by ring
        _ ≡ ι * g₀ [MOD 5 ^ r] := hγ.mul_left _
    · exact mul_nonneg (WtP_nonneg _ _ _ _) (WtP_nonneg _ _ _ _)
    · exact le_refl _
  · apply Finset.sum_nonpos
    intro z _
    split_ifs with h1
    · exfalso
      apply hw
      have e1 : w + 10 ^ d * z ≡ 0 [MOD 5 ^ d] := by
        have := h1.of_dvd (pow_dvd_pow 5 (Nat.le_add_right d r))
        refine this.trans (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left dvd_rfl _))
      have e2 : 10 ^ d * z ≡ 0 [MOD 5 ^ d] :=
        Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (by norm_num) d) z)
      have e3 := Nat.ModEq.add_right_cancel e2 (by simpa using e1)
      exact Nat.modEq_zero_iff_dvd.1 e3
    · exact le_refl 0

lemma sum_SwP_mod_le {p : ℕ → Bool} {d r F : ℕ} (hF : ∀ v : ℤ, fibP (psh p r) d v ≤ F)
    (G : ℕ → ℝ) (hG : ∀ x, 0 ≤ G x) :
    ∑ a ∈ SwP p (d + r), G (a % 10 ^ r) ≤ F * ∑ a₁ ∈ SwP p r, G a₁ := by
  rw [Nat.add_comm d r, sum_SwP_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a₁ ha₁
  have hlt : a₁ < 10 ^ r := (mem_pw.1 (mem_SwP.1 ha₁).1).1
  have : ∀ a₂ ∈ (pw (psh p r) d).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa r d a₁ [ZMOD 2 ^ d]),
      G ((a₁ + 10 ^ r * a₂) % 10 ^ r) = G a₁ := by
    intro a₂ _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_highP_le hF) (hG a₁)

/-- **Proposition 2.3 with prescribed zeros.** -/
theorem charSumP_le (p : ℕ → Bool) (hp : p 0 = false) {d r k' F ω ωb ι : ℕ} (hr : 1 ≤ r)
    (hF : ∀ v : ℤ, fibP (psh p r) d v ≤ F)
    (hω : 2 ^ period (d + r) = 1 + 5 ^ (d + r) * ω) (hωb : ω * ωb ≡ 1 [MOD 5 ^ (d + r)])
    (hι : 2 ^ d * ι ≡ 1 [MOD 5 ^ r]) :
    ‖∑ x ∈ SwP p (2 * (d + r)),
        ex ((5 ^ d * k' * dlog (2 * (d + r)) x : ℕ) / period (2 * (d + r)))‖ ≤
      5 ^ (d + r) * F * ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w),
        WtP (fun i => p (2 * (d + r) - 1 - i)) d w 0 *
          MstarP p (psh (fun i => p (2 * (d + r) - 1 - i)) d) r (ι * (k' * ωb * 4 ^ (d + r)))
            (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d) := by
  set s := d + r with hs
  have hs1 : 1 ≤ s := by omega
  set c := k' * ωb with hc
  set u := ι * (c * 4 ^ s) with hu
  set q : ℕ → Bool := fun i => p (2 * s - 1 - i) with hq
  set G : ℕ → ℝ := fun a₁ => ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), WtP q d w 0 *
    ∑ z ∈ (range (10 ^ r)).filter (fun z => (z + ι * (w / 5 ^ d)) * a₁ ≡ u [MOD 5 ^ r]),
      WtP (psh q d) r z ((w : ℝ) / 10 ^ d) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun w _ =>
    mul_nonneg (WtP_nonneg _ _ _ _) (Finset.sum_nonneg fun z _ => WtP_nonneg _ _ _ _)
  have hqs : ∀ i < s, q i = psh p s (s - 1 - i) := by
    intro i hi
    simp only [hq, psh_apply]
    congr 1
    omega
  have hinner : ∀ a ∈ SwP p s,
      ‖∑ v ∈ (pw (psh p s) s).filter (fun v : ℕ => (v : ℤ) ≡ kappa s s a [ZMOD 2 ^ s]),
          ex ((c * (2 ^ s * modInv a (5 ^ (s + s)) * v) : ℕ) / 5 ^ r)‖ ≤
        5 ^ s * G (a % 10 ^ r) := by
    intro a ha
    have ha5 := not_five_dvd_of_mem_SwP hp hs1 ha
    set ab := modInv a (5 ^ (s + s)) with habdef
    have hab : a * ab ≡ 1 [MOD 5 ^ (s + s)] :=
      modInv_spec (Nat.one_le_pow _ _ (by norm_num)) (coprime_five_pow ha5 _)
    have h2a : 2 ^ s ∣ a := (mem_SwP.1 ha).2
    have hfilt : (pw (psh p s) s).filter (fun v : ℕ => (v : ℤ) ≡ kappa s s a [ZMOD 2 ^ s]) =
        (pw (psh p s) s).filter (fun v => 2 ^ s ∣ a / 2 ^ s + 5 ^ s * v) := by
      apply Finset.filter_congr
      intro v _
      rw [← kappa_spec h2a v]
      obtain ⟨A, hA⟩ := h2a
      rw [hA, Nat.mul_div_cancel_left _ (by positivity), pow_add,
        show 2 ^ s * A + 10 ^ s * v = 2 ^ s * (A + 5 ^ s * v) by
          rw [show (10 : ℕ) ^ s = 2 ^ s * 5 ^ s by rw [← mul_pow]; norm_num]; ring]
      exact Nat.mul_dvd_mul_iff_left (by positivity)
    rw [hfilt, sum_filter_dvd_eq']
    set hm : ℕ → ℕ := fun m => m * 5 ^ (2 * s) + c * 4 ^ s * ab * 5 ^ d with hhm
    have hcomb : ∀ m v : ℕ, ex ((m * (a / 2 ^ s + 5 ^ s * v) : ℕ) / (2 ^ s : ℕ)) *
        ex ((c * (2 ^ s * ab * v) : ℕ) / 5 ^ r) =
          ex ((m * (a / 2 ^ s) : ℕ) / (2 ^ s : ℕ)) * ex ((hm m * v : ℕ) / 10 ^ s) := by
      intro m v
      exact ex_freq
    simp_rw [hcomb, ← Finset.mul_sum]
    calc ‖(1 / 2 ^ s : ℂ) * ∑ m ∈ range (2 ^ s), ex ((m * (a / 2 ^ s) : ℕ) / (2 ^ s : ℕ)) *
            ∑ v ∈ pw (psh p s) s, ex ((hm m * v : ℕ) / 10 ^ s)‖
        ≤ (1 / 2 ^ s) * ∑ m ∈ range (2 ^ s),
            ‖∑ v ∈ pw (psh p s) s, ex ((hm m * v : ℕ) / 10 ^ s)‖ := by
          rw [norm_mul]
          refine mul_le_mul (le_of_eq (by simp)) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [norm_mul, norm_ex, one_mul]
      _ = 5 ^ s * ∑ m ∈ range (2 ^ s), WtP q s (hm m % 10 ^ s) 0 := by
          simp_rw [norm_sum_freqP (psh p s) q s _ hqs]
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          rw [show (10 : ℝ) ^ s = 2 ^ s * 5 ^ s by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ 5 ^ s * ∑ h ∈ (range (10 ^ s)).filter
            (fun h => h ≡ c * 4 ^ s * ab * 5 ^ d [MOD 5 ^ s]), WtP q s h 0 :=
          mul_le_mul_of_nonneg_left (sum_freq_le_gen (d := d) (r := r) (c := c) (ab := ab)
            (fun h => WtP q s h 0) (fun h => WtP_nonneg _ _ _ _)) (by positivity)
      _ ≤ 5 ^ s * G (a % 10 ^ r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_split_freq_leP q hι
          have e1 : a % 10 ^ r ≡ a [MOD 5 ^ r] := by
            rw [show (10 : ℕ) ^ r = 2 ^ r * 5 ^ r by rw [← mul_pow]; norm_num]
            exact (Nat.mod_modEq _ _).of_mul_left _
          have e2 : a * ab ≡ 1 [MOD 5 ^ r] := hab.of_dvd (pow_dvd_pow 5 (by omega))
          calc c * 4 ^ s * ab * (a % 10 ^ r) ≡ c * 4 ^ s * ab * a [MOD 5 ^ r] := e1.mul_left _
            _ = c * 4 ^ s * (a * ab) := by ring
            _ ≡ c * 4 ^ s * 1 [MOD 5 ^ r] := e2.mul_left _
            _ = c * 4 ^ s := mul_one _
  rw [show 2 * s = s + s by ring, sum_SwP_add]
  have hfac : ∀ a ∈ SwP p s,
      ∑ v ∈ (pw (psh p s) s).filter (fun v : ℕ => (v : ℤ) ≡ kappa s s a [ZMOD 2 ^ s]),
        ex ((5 ^ d * k' * dlog (s + s) (a + 10 ^ s * v) : ℕ) / period (s + s)) =
        ex ((5 ^ d * k' * dlog (s + s) a : ℕ) / period (s + s)) *
          ∑ v ∈ (pw (psh p s) s).filter (fun v : ℕ => (v : ℤ) ≡ kappa s s a [ZMOD 2 ^ s]),
            ex ((c * (2 ^ s * modInv a (5 ^ (s + s)) * v) : ℕ) / 5 ^ r) := by
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have ha5 := not_five_dvd_of_mem_SwP hp hs1 ha
    have hab : a * modInv a (5 ^ (s + s)) ≡ 1 [MOD 5 ^ (2 * (d + r))] := by
      rw [show 2 * (d + r) = s + s by ring]
      exact modInv_spec (Nat.one_le_pow _ _ (by norm_num)) (coprime_five_pow ha5 _)
    have := ex_dlog_split (k' := k') (v := v) hr hω hωb ha5 hab
    rw [show 2 * (d + r) = s + s by ring] at this
    exact this
  rw [Finset.sum_congr rfl hfac]
  calc ‖∑ a ∈ SwP p s, ex ((5 ^ d * k' * dlog (s + s) a : ℕ) / period (s + s)) *
          ∑ v ∈ (pw (psh p s) s).filter (fun v : ℕ => (v : ℤ) ≡ kappa s s a [ZMOD 2 ^ s]),
            ex ((c * (2 ^ s * modInv a (5 ^ (s + s)) * v) : ℕ) / 5 ^ r)‖
      ≤ ∑ a ∈ SwP p s, 5 ^ s * G (a % 10 ^ r) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul, norm_ex, one_mul]
        exact hinner a ha
    _ = 5 ^ s * ∑ a ∈ SwP p (d + r), G (a % 10 ^ r) := by rw [Finset.mul_sum]
    _ ≤ 5 ^ s * (F * ∑ a₁ ∈ SwP p r, G a₁) :=
        mul_le_mul_of_nonneg_left (sum_SwP_mod_le hF G hG0) (by positivity)
    _ = _ := by
        rw [← mul_assoc]
        congr 1
        rw [hG, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.mul_sum]
        rfl

end ZeroFreePowers
