import ZeroFreePowers.Fourier

/-!
# Proposition 2.7: summation over frequencies

Combines the Fourier bound for `T_j` with Proposition 2.3 (character sums), Corollary 2.5
(continuation), Lemma 2.6 (averaging) and the certificates, to bound
`(2/P) ∑_{k=1}^{P/2} |G_k| |Φ_k|`.

The frequencies are grouped by `d = ν₅(k)` (`sum_Icc_five_split`). For `d < s` the frequencies
`k = 5^d k'` are cut into blocks of `5^b` consecutive values of `k'` (`sum_blocks_le`); inside a
block the residues `u(k') mod 5^b` are distinct units (`sum_block_Mstar_le`).
-/

namespace ZeroFreePowers

open Finset

/-- **The statement of Certificate 3** (one residue class). -/
def CertH0 (h₀ : ℝ) : Prop :=
  ∀ d : ℕ, ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), Wt d w 0 ≤ h₀ ^ d

/-! ### Grouping frequencies by their power of 5 -/

/-- `∑_{k=1}^N f(k) = ∑_{d<s} ∑_{k' ≤ N/5^d, 5 ∤ k'} f(5^d k') + ∑_{k' ≤ N/5^s} f(5^s k')`. -/
lemma sum_Icc_five_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∀ s : ℕ, ∑ k ∈ Icc 1 N, f k =
      ∑ d ∈ range s, ∑ k' ∈ (Icc 1 (N / 5 ^ d)).filter (fun k' => ¬ 5 ∣ k'), f (5 ^ d * k') +
        ∑ k' ∈ Icc 1 (N / 5 ^ s), f (5 ^ s * k') := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (N / 5 ^ s)) (fun k' => ¬ 5 ∣ k')]
    congr 1
    -- the multiples of 5
    apply Finset.sum_nbij' (fun k' => k' / 5) (fun k'' => 5 * k'')
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_Icc, not_not] at hk'
      simp only [Finset.mem_Icc]
      obtain ⟨⟨h1, h2⟩, h5⟩ := hk'
      refine ⟨by omega, ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right h2
    · intro k'' hk''
      simp only [Finset.mem_Icc] at hk''
      simp only [Finset.mem_filter, Finset.mem_Icc, not_not]
      refine ⟨⟨by omega, ?_⟩, dvd_mul_right 5 k''⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk''
      have := hk''.2
      have h5 := Nat.div_mul_le_self (N / 5 ^ s) 5
      omega
    · intro k' hk'
      simp only [Finset.mem_filter, not_not] at hk'
      exact Nat.mul_div_cancel' hk'.2
    · intro k'' _
      simp
    · intro k' hk'
      simp only [Finset.mem_filter, not_not] at hk'
      obtain ⟨q, hq⟩ := hk'.2
      rw [hq, Nat.mul_div_cancel_left q (by norm_num), pow_succ, mul_assoc]

/-! ### Blocks -/

/-- A sum weighted by a decreasing kernel, cut into blocks of length `B`. -/
lemma sum_blocks_le {B M : ℕ} (κ h : ℕ → ℝ) (hκ : ∀ k, 0 ≤ κ k) (hh : ∀ k, 0 ≤ h k)
    (hanti : ∀ k k', 1 ≤ k → k ≤ k' → κ k' ≤ κ k) {H : ℝ}
    (hH : ∀ q < M, ∑ k ∈ Icc (q * B + 1) ((q + 1) * B), h k ≤ H) :
    ∑ k ∈ Icc 1 (M * B), κ k * h k ≤ H * ∑ q ∈ range M, κ (q * B + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Icc 1 ((M + 1) * B) = Icc 1 (M * B) ∪ Icc (M * B + 1) ((M + 1) * B) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; constructor
      · intro hk; by_cases h : k ≤ M * B
        · left; omega
        · right; omega
      · rintro (hk | hk)
        · constructor
          · omega
          · exact hk.2.trans (Nat.mul_le_mul_right B (Nat.le_succ M))
        · omega
    have hdisj : Disjoint (Icc 1 (M * B)) (Icc (M * B + 1) ((M + 1) * B)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, mul_add]
    apply add_le_add (ih fun q hq => hH q (by omega))
    calc ∑ k ∈ Icc (M * B + 1) ((M + 1) * B), κ k * h k
        ≤ ∑ k ∈ Icc (M * B + 1) ((M + 1) * B), κ (M * B + 1) * h k := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Icc] at hk
          exact mul_le_mul_of_nonneg_right (hanti _ _ (by omega) hk.1) (hh k)
      _ = κ (M * B + 1) * ∑ k ∈ Icc (M * B + 1) ((M + 1) * B), h k := by rw [Finset.mul_sum]
      _ ≤ κ (M * B + 1) * H := mul_le_mul_of_nonneg_left (hH M (by omega)) (hκ _)
      _ = H * κ (M * B + 1) := by ring

/-- Inside one block of `5^b` consecutive `k'`, the residues `D k' mod 5^b` are distinct units. -/
lemma sum_block_Mstar_le {b D q : ℕ} (hD : ¬ 5 ∣ D) (c : ℕ) (t : ℝ) :
    ∑ k' ∈ (Icc (q * 5 ^ b + 1) ((q + 1) * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
        Mstar b (D * k') c t ≤
      ∑ u ∈ (range (5 ^ b)).filter (fun u => Nat.Coprime u (5 ^ b)), Mstar b u c t := by
  have hcongr : ∀ u, Mstar b u c t = Mstar b (u % 5 ^ b) c t := by
    intro u
    unfold Mstar
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.filter_congr
    intro z _
    exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm, fun h => h.trans (Nat.mod_modEq _ _)⟩
  simp_rw [hcongr (D * _)]
  have hinj : Set.InjOn (fun k' => D * k' % 5 ^ b)
      ↑((Icc (q * 5 ^ b + 1) ((q + 1) * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k')) := by
    intro k hk k' hk' h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk hk'
    have h1 : D * k ≡ D * k' [MOD 5 ^ b] := h
    have h2 : k ≡ k' [MOD 5 ^ b] :=
      Nat.ModEq.cancel_left_of_coprime (coprime_five_pow hD b).symm h1
    have h3 := (Nat.modEq_iff_dvd' (by omega : min k k' ≤ max k k')).1 (by
      rcases le_total k k' with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]; exact h2
      · simp only [min_eq_right hle, max_eq_left hle]; exact h2.symm)
    have hlt : max k k' - min k k' < 5 ^ b := by
      rw [add_mul, one_mul] at hk hk'
      omega
    have := Nat.eq_zero_of_dvd_of_lt h3 hlt
    omega
  rw [← Finset.sum_image (f := fun u => Mstar b u c t) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk'
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, ← Nat.Coprime, Nat.coprime_comm]
    exact Nat.Coprime.mul_left (coprime_five_pow hD b) (coprime_five_pow hk'.2 b)
  · intro u _ _
    exact Mstar_nonneg _ _ _ _

/-! ### Harmonic sums and logarithms -/

lemma log_five_le_two : Real.log 5 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

lemma log_le_two_mul {M j : ℕ} (hM : M ≤ 5 ^ j) : Real.log M ≤ 2 * j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp
  calc Real.log M ≤ Real.log ((5 : ℝ) ^ j) :=
        Real.log_le_log (by exact_mod_cast hM0) (by exact_mod_cast hM)
    _ = j * Real.log 5 := by rw [Real.log_pow]
    _ ≤ j * 2 := mul_le_mul_of_nonneg_left log_five_le_two (by positivity)
    _ = 2 * j := by ring

lemma sum_range_inv_le {M j : ℕ} (hM : M ≤ 5 ^ j) :
    ∑ q ∈ range M, (1 : ℝ) / (q + 1) ≤ 1 + 2 * j := by
  have h1 : ∑ q ∈ range M, (1 : ℝ) / (q + 1) = (harmonic M : ℝ) := by
    rw [harmonic]
    push_cast
    exact Finset.sum_congr rfl fun q _ => by rw [one_div]
  rw [h1]
  exact (harmonic_le_one_add_log M).trans (by linarith [log_le_two_mul hM])

lemma sum_Icc_inv_le {N j : ℕ} (hN : N ≤ 5 ^ j) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 1 + 2 * j := by
  have : ∑ k ∈ Icc 1 N, (1 : ℝ) / k = ∑ q ∈ range N, (1 : ℝ) / (q + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show N + 1 - 1 = N by omega]
    apply Finset.sum_congr rfl
    intro q _
    push_cast
    ring
  rw [this]
  exact sum_range_inv_le hN

/-! ### The inner sum over one class of frequencies -/

/-- The inner sum `∑_{k' ≤ Q, 5 ∤ k'} min(X, P_l/(2k')) M*_r(D k', c, t)`. -/
lemma inner_le {C η Cρ ρ : ℝ} (hA : CertAffine C η) (hR : CertRho Cρ ρ) (hC1 : 1 ≤ C)
    (hC8 : C ≤ 8) (hη : 1 ≤ η) (hρ : 0 < ρ) (hCρ : 0 ≤ Cρ)
    {r b M j D c : ℕ} (hbr : b ≤ r) (hD : ¬ 5 ∣ D) {t X Pl : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hX : 0 ≤ X) (hPl : 0 < Pl) (hκ1 : min X (Pl / 2) ≤ Pl / 5 ^ b) (hM : M ≤ 5 ^ j) :
    ∑ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
        min X (Pl / (2 * k')) * Mstar r (D * k') c t ≤
      320 * (1 + r) ^ 3 * η ^ (r - b) * (10 ^ 11 * lam ^ b) * (Cρ * ρ ^ b) *
        (Pl / 5 ^ b) * (1 + 2 * j) := by
  set B := 5 ^ b with hB
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
  set H := 320 * (1 + r) ^ 3 * η ^ (r - b) * (10 ^ 11 * lam ^ b) * (Cρ * ρ ^ b) with hHdef
  rw [Finset.sum_filter]
  have hlam := lam_pos
  -- the block bound
  have hblock : ∀ q < M, ∑ k ∈ Icc (q * B + 1) ((q + 1) * B),
      (if ¬ 5 ∣ k then Mstar r (D * k) c t else 0) ≤ H := by
    intro q _
    rw [← Finset.sum_filter]
    calc ∑ k ∈ (Icc (q * B + 1) ((q + 1) * B)).filter (fun k => ¬ 5 ∣ k), Mstar r (D * k) c t
        ≤ ∑ k ∈ (Icc (q * B + 1) ((q + 1) * B)).filter (fun k => ¬ 5 ∣ k),
            320 * (1 + r) ^ 3 * η ^ (r - b) * Mstar b (D * k) c t := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_filter] at hk
          have hu : ¬ 5 ∣ D * k := by
            intro h
            rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
            · exact hD h
            · exact hk.2 h
          exact Mstar_le_of_le hA hC1 hC8 hη hbr hu ht0 ht1
      _ = 320 * (1 + r) ^ 3 * η ^ (r - b) *
            ∑ k ∈ (Icc (q * B + 1) ((q + 1) * B)).filter (fun k => ¬ 5 ∣ k), Mstar b (D * k) c t :=
          by rw [Finset.mul_sum]
      _ ≤ 320 * (1 + r) ^ 3 * η ^ (r - b) *
            ∑ u ∈ (range (5 ^ b)).filter (fun u => Nat.Coprime u (5 ^ b)), Mstar b u c t :=
          mul_le_mul_of_nonneg_left (sum_block_Mstar_le hD c t) (by positivity)
      _ ≤ 320 * (1 + r) ^ 3 * η ^ (r - b) * ((Sw b).card * Wsum b t) :=
          mul_le_mul_of_nonneg_left (sum_Mstar_le b c t) (by positivity)
      _ ≤ H := by
          rw [hHdef, mul_assoc (320 * (1 + (r : ℝ)) ^ 3 * η ^ (r - b))]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ (hR b t ht0 ht1) (Wsum_nonneg _ _) (by positivity)
          rw [card_Sw]
          exact fib_le b 0
  have hsum := sum_blocks_le (B := B) (M := M) (fun k => min X (Pl / (2 * k)))
    (fun k => if ¬ 5 ∣ k then Mstar r (D * k) c t else 0)
    (fun k => le_min hX (by positivity))
    (fun k => by split_ifs <;> first | exact Mstar_nonneg _ _ _ _ | exact le_refl 0)
    (fun k k' hk hkk' => by
      apply min_le_min_left
      apply div_le_div_of_nonneg_left hPl.le (by positivity)
      have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
      linarith)
    hblock
  -- the kernel over the block starts
  have hkern : ∑ q ∈ range M, min X (Pl / (2 * ((q * B + 1 : ℕ) : ℝ))) ≤
      (Pl / B) * (1 + 2 * j) := by
    calc ∑ q ∈ range M, min X (Pl / (2 * ((q * B + 1 : ℕ) : ℝ)))
        ≤ ∑ q ∈ range M, (Pl / B) * (1 / (q + 1)) := by
          apply Finset.sum_le_sum
          intro q _
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · have h01 : ((0 * B + 1 : ℕ) : ℝ) = 1 := by simp
            rw [h01, mul_one, Nat.cast_zero, zero_add, div_one, mul_one, hB]
            push_cast
            exact hκ1
          · refine (min_le_right _ _).trans ?_
            have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
            have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
            rw [div_le_iff₀ (by positivity)]
            push_cast
            rw [show Pl / ↑B * (1 / (↑q + 1)) * (2 * (↑q * ↑B + 1)) =
              Pl * ((2 * (↑q * ↑B + 1)) / (↑B * (↑q + 1))) by field_simp]
            have : (1 : ℝ) ≤ (2 * (↑q * ↑B + 1)) / (↑B * (↑q + 1)) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            nlinarith
      _ = (Pl / B) * ∑ q ∈ range M, (1 : ℝ) / (q + 1) := by rw [Finset.mul_sum]
      _ ≤ (Pl / B) * (1 + 2 * j) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_le hM) (by positivity)
  have hH0 : 0 ≤ H := by positivity
  calc ∑ k ∈ Icc 1 (M * B), (if ¬ 5 ∣ k then min X (Pl / (2 * k)) * Mstar r (D * k) c t else 0)
      = ∑ k ∈ Icc 1 (M * B), min X (Pl / (2 * k)) *
          (if ¬ 5 ∣ k then Mstar r (D * k) c t else 0) := by
        apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
    _ ≤ H * ∑ q ∈ range M, min X (Pl / (2 * ((q * B + 1 : ℕ) : ℝ))) := hsum
    _ ≤ H * ((Pl / B) * (1 + 2 * j)) := mul_le_mul_of_nonneg_left hkern hH0
    _ = _ := by rw [hHdef, hB]; push_cast; ring

/-! ### One conductor `5^(j-d)` with `d < s` -/

lemma period_two_mul_eq {s : ℕ} : period (2 * s) = 4 * 5 ^ (2 * s - 1) := rfl

lemma half_period_div {s d : ℕ} (hd : d ≤ 2 * s - 1) :
    period (2 * s) / 2 / 5 ^ d = 2 * 5 ^ (2 * s - 1 - d) := by
  rw [period_two_mul_eq, show 4 * 5 ^ (2 * s - 1) = 2 * (2 * 5 ^ (2 * s - 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num), show 2 * s - 1 = (2 * s - 1 - d) + d by omega,
    pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity), Nat.add_sub_cancel]

/-- The constants in the bound for one conductor. -/
lemma conductor_algebra {η ρ h₀ Cρ Pl : ℝ} (hη : 1 ≤ η) (hρ : 0 < ρ) (hh0 : 0 ≤ h₀)
    (hh0ρ : h₀ ≤ ρ) (hCρ : 0 ≤ Cρ) (hPl : 0 < Pl) (hg1 : lam * ρ ≤ 5 * η)
    {s d r b x : ℕ} (hs : s = d + r) (hbr : b ≤ r) (hx : x ≤ d + b) :
    2 / (5 ^ d * Pl) * 5 ^ s * (10 ^ 11 * lam ^ d) * h₀ ^ d *
      (320 * (1 + r) ^ 3 * η ^ (r - b) * (10 ^ 11 * lam ^ b) * (Cρ * ρ ^ b) * (Pl / 5 ^ b) *
        (1 + 2 * ((2 * s : ℕ) : ℝ))) ≤
      1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * (5 * η) ^ s * (lam * ρ / (5 * η)) ^ x := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + b := ⟨r - b, by omega⟩
  subst hs
  have hlam := lam_pos
  set g := lam * ρ / (5 * η) with hg
  set q := lam * h₀ / (5 * η) with hq
  have hg0 : 0 < g := by positivity
  have hg1' : g ≤ 1 := by rw [hg, div_le_one (by positivity)]; exact hg1
  have hq0 : 0 ≤ q := by positivity
  have hqg : q ≤ g := by
    rw [hq, hg]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hh0ρ hlam.le
  -- the identity
  have hY : 2 / (5 ^ d * Pl) * 5 ^ (d + (r' + b)) * (10 ^ 11 * lam ^ d) * h₀ ^ d *
      (320 * (1 + ((r' + b : ℕ) : ℝ)) ^ 3 * η ^ (r' + b - b) * (10 ^ 11 * lam ^ b) *
        (Cρ * ρ ^ b) * (Pl / 5 ^ b) * (1 + 2 * ((2 * (d + (r' + b)) : ℕ) : ℝ))) =
      640 * 10 ^ 22 * Cρ * (1 + ((r' + b : ℕ) : ℝ)) ^ 3 * (1 + 2 * ((2 * (d + (r' + b)) : ℕ) : ℝ)) *
        ((5 * η) ^ (d + (r' + b)) * q ^ d * g ^ b) := by
    rw [Nat.add_sub_cancel, hq, hg]
    simp only [pow_add, mul_pow, div_pow]
    field_simp
    ring
  rw [hY]
  have hqg' : q ^ d * g ^ b ≤ g ^ x := by
    calc q ^ d * g ^ b ≤ g ^ d * g ^ b :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqg d) (by positivity)
      _ = g ^ (d + b) := by rw [pow_add]
      _ ≤ g ^ x := pow_le_pow_of_le_one hg0.le hg1' hx
  have hpoly : (1 + ((r' + b : ℕ) : ℝ)) ^ 3 * (1 + 2 * ((2 * (d + (r' + b)) : ℕ) : ℝ)) ≤
      2 * (1 + 2 * ((d + (r' + b) : ℕ) : ℝ)) ^ 4 := by
    push_cast
    have h1 : (1 + ((r' : ℝ) + b)) ≤ 1 + 2 * ((d : ℝ) + (r' + b)) := by
      have : (0 : ℝ) ≤ d := by positivity
      have : (0 : ℝ) ≤ r' + b := by positivity
      linarith
    have h2 : (1 + 2 * (2 * ((d : ℝ) + (r' + b)))) ≤ 2 * (1 + 2 * ((d : ℝ) + (r' + b))) := by
      linarith
    have h0 : (0 : ℝ) ≤ 1 + ((r' : ℝ) + b) := by positivity
    calc (1 + ((r' : ℝ) + b)) ^ 3 * (1 + 2 * (2 * ((d : ℝ) + (r' + b))))
        ≤ (1 + 2 * ((d : ℝ) + (r' + b))) ^ 3 * (2 * (1 + 2 * ((d : ℝ) + (r' + b)))) :=
          mul_le_mul (pow_le_pow_left₀ h0 h1 3) h2 (by positivity) (by positivity)
      _ = 2 * (1 + 2 * ((d : ℝ) + (r' + b))) ^ 4 := by ring
  have h5 : (0 : ℝ) ≤ (5 * η) ^ (d + (r' + b)) := by positivity
  calc 640 * 10 ^ 22 * Cρ * (1 + ((r' + b : ℕ) : ℝ)) ^ 3 * (1 + 2 * ((2 * (d + (r' + b)) : ℕ) : ℝ)) *
        ((5 * η) ^ (d + (r' + b)) * q ^ d * g ^ b)
      = 640 * 10 ^ 22 * Cρ * ((1 + ((r' + b : ℕ) : ℝ)) ^ 3 * (1 + 2 * ((2 * (d + (r' + b)) : ℕ) : ℝ))) *
          ((5 * η) ^ (d + (r' + b)) * (q ^ d * g ^ b)) := by ring
    _ ≤ 640 * 10 ^ 22 * Cρ * (2 * (1 + 2 * ((d + (r' + b) : ℕ) : ℝ)) ^ 4) *
          ((5 * η) ^ (d + (r' + b)) * g ^ x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
          (mul_le_mul_of_nonneg_left hqg' h5) (by positivity) (by positivity)
    _ = 1280 * 10 ^ 22 * Cρ * (1 + 2 * ((d + (r' + b) : ℕ) : ℝ)) ^ 4 * (5 * η) ^ (d + (r' + b)) *
          g ^ x := by ring

/-- **One conductor.** -/
lemma big_term_le {C η Cρ ρ h₀ : ℝ} (hA : CertAffine C η) (hR : CertRho Cρ ρ) (hH : CertH0 h₀)
    (hC1 : 1 ≤ C) (hC8 : C ≤ 8) (hη : 1 ≤ η) (hρ : 0 < ρ) (hCρ : 0 ≤ Cρ) (hh0 : 0 ≤ h₀)
    (hh0ρ : h₀ ≤ ρ) (hg1 : lam * ρ ≤ 5 * η)
    {s d ℓ A L : ℕ} {X : ℝ} (hd : d < s) (hℓ1 : s - 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * s - 1)
    (hLX : (L : ℝ) ≤ X) (hX : X ≤ 5 ^ ℓ) (hX0 : 0 ≤ X) :
    2 / period (2 * s) * ∑ k' ∈ (Icc 1 (period (2 * s) / 2 / 5 ^ d)).filter (fun k' => ¬ 5 ∣ k'),
        ‖Gsum (period (2 * s)) A L (5 ^ d * k')‖ * ‖Phi (2 * s) (5 ^ d * k')‖ ≤
      1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * (5 * η) ^ s *
        (lam * ρ / (5 * η)) ^ (2 * s - 1 - ℓ) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = d + r := ⟨s - d, by omega⟩
  have hr : 1 ≤ r := by omega
  set s := d + r with hs
  have hs1 : 1 ≤ s := by omega
  set x := 2 * s - 1 - ℓ with hx
  set b := x - d with hb
  have hxs : x ≤ s := by omega
  have hbr : b ≤ r := by omega
  have hlam := lam_pos
  set g := lam * ρ / (5 * η) with hgdef
  have hg0 : 0 < g := by positivity
  have hg1' : g ≤ 1 := by rw [hgdef, div_le_one (by positivity)]; exact hg1
  -- the auxiliary units
  obtain ⟨ω, hω, hω5⟩ := exists_omega hs1
  obtain ⟨ωb, hωb⟩ := exists_mul_modEq_one (e := ω) (M := 5 ^ s) (Nat.one_le_pow _ _ (by norm_num))
    (coprime_five_pow hω5 s)
  obtain ⟨ι, hι⟩ := exists_mul_modEq_one (e := 2 ^ d) (M := 5 ^ r)
    (Nat.one_le_pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have hωb5 : ¬ 5 ∣ ωb := by
    intro h
    have h1 : ω * ωb % 5 = 1 % 5 := hωb.of_dvd (dvd_pow_self 5 (by omega))
    have : 5 ∣ ω * ωb := Dvd.dvd.mul_left h ω
    omega
  have hι5 : ¬ 5 ∣ ι := by
    intro h
    have h1 : 2 ^ d * ι % 5 = 1 % 5 := hι.of_dvd (dvd_pow_self 5 (by omega))
    have : 5 ∣ 2 ^ d * ι := Dvd.dvd.mul_left h _
    omega
  set D := ι * ωb * 4 ^ s with hD
  have hD5 : ¬ 5 ∣ D := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
    · rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
      · exact hι5 h
      · exact hωb5 h
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h; omega
  set F := ⌊(10 : ℝ) ^ 11 * lam ^ d⌋₊ with hF
  have hFb : ∀ v : ℤ, fib d v ≤ F := fun v => Nat.le_floor (fib_le d v)
  have hFr : (F : ℝ) ≤ 10 ^ 11 * lam ^ d := Nat.floor_le (by positivity)
  -- the lengths
  set Pl : ℕ := 4 * 5 ^ (2 * s - 1 - d) with hPl
  have hP : period (2 * s) = 5 ^ d * Pl := by
    have e : 2 * s - 1 = d + (2 * s - 1 - d) := by omega
    rw [period_two_mul_eq, hPl]
    conv_lhs => rw [e]
    rw [pow_add]; ring
  have hPl0 : (0 : ℝ) < Pl := by positivity
  set M := 2 * 5 ^ (2 * s - 1 - d - b) with hM
  have hQ : period (2 * s) / 2 / 5 ^ d = M * 5 ^ b := by
    rw [half_period_div (by omega), hM, mul_assoc, ← pow_add, show 2 * s - 1 - d - b + b =
      2 * s - 1 - d by omega]
  have hM5 : M ≤ 5 ^ (2 * s) := by
    rw [hM]
    calc 2 * 5 ^ (2 * s - 1 - d - b) ≤ 5 * 5 ^ (2 * s - 1 - d - b) := by omega
      _ = 5 ^ (2 * s - 1 - d - b + 1) := by ring
      _ ≤ 5 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the kernel bound at the first block
  have hκ1 : min X ((Pl : ℝ) / 2) ≤ (Pl : ℝ) / 5 ^ b := by
    by_cases hdx : d ≤ x
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by positivity)]
      calc X * 5 ^ b ≤ 5 ^ ℓ * 5 ^ b := mul_le_mul_of_nonneg_right hX (by positivity)
        _ = 5 ^ (2 * s - 1 - d) := by rw [← pow_add]; congr 1; omega
        _ ≤ Pl := by rw [hPl]; push_cast; linarith [pow_pos (by norm_num : (0 : ℝ) < 5) (2 * s - 1 - d)]
    · have : b = 0 := by omega
      rw [this, pow_zero, div_one]
      exact (min_le_right _ _).trans (by linarith)
  -- the inner sum, uniformly in `c, t`
  set Ib := 320 * (1 + r) ^ 3 * η ^ (r - b) * (10 ^ 11 * lam ^ b) * (Cρ * ρ ^ b) *
    ((Pl : ℝ) / 5 ^ b) * (1 + 2 * ((2 * s : ℕ) : ℝ)) with hIb
  have hinner : ∀ c : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∑ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
        min X ((Pl : ℝ) / (2 * k')) * Mstar r (D * k') c t ≤ Ib :=
    fun c t ht0 ht1 => inner_le hA hR hC1 hC8 hη hρ hCρ hbr hD5 ht0 ht1 hX0 hPl0 hκ1 hM5
  -- each frequency
  have hfreq : ∀ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
      ‖Gsum (period (2 * s)) A L (5 ^ d * k')‖ * ‖Phi (2 * s) (5 ^ d * k')‖ ≤
        min X ((Pl : ℝ) / (2 * k')) * (5 ^ s * F * ∑ w ∈ (range (10 ^ d)).filter
          (fun w => 5 ^ d ∣ w), Wt d w 0 * Mstar r (D * k') (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d)) := by
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk'
    apply mul_le_mul _ _ (norm_nonneg _) (le_min hX0 (by positivity))
    · apply le_min ((norm_Gsum_le_L _ _ _ _).trans hLX)
      have h2 : 2 * (5 ^ d * k') ≤ period (2 * s) := by
        have := hk'.1.2
        rw [← hQ] at this
        have h3 : 5 ^ d * k' ≤ period (2 * s) / 2 := by
          calc 5 ^ d * k' ≤ 5 ^ d * (period (2 * s) / 2 / 5 ^ d) := Nat.mul_le_mul_left _ this
            _ ≤ period (2 * s) / 2 := Nat.mul_div_le _ _
        omega
      refine (norm_Gsum_le (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity)
        (by omega))) h2).trans (le_of_eq ?_)
      rw [hP]
      push_cast
      field_simp
    · rw [norm_Phi_eq (by omega), show 2 * s = 2 * (d + r) by rfl]
      have := charSum_le (k' := k') hr hFb hω hωb hι
      refine this.trans (le_of_eq ?_)
      congr 2
      funext w
      congr 2
      rw [hD]; ring
  rw [hQ]
  set Sw' := ∑ w ∈ (range (10 ^ d)).filter (fun w => 5 ^ d ∣ w), Wt d w 0 with hSw'
  have hSwle : Sw' ≤ h₀ ^ d := hH d
  have hSw0 : 0 ≤ Sw' := Finset.sum_nonneg fun _ _ => Wt_nonneg _ _ _
  have hP' : (period (2 * s) : ℝ) = 5 ^ d * Pl := by rw [hP]; push_cast; ring
  calc 2 / (period (2 * s) : ℝ) * ∑ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
        ‖Gsum (period (2 * s)) A L (5 ^ d * k')‖ * ‖Phi (2 * s) (5 ^ d * k')‖
      ≤ 2 / (period (2 * s) : ℝ) * ∑ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
          min X ((Pl : ℝ) / (2 * k')) * (5 ^ s * F * ∑ w ∈ (range (10 ^ d)).filter
            (fun w => 5 ^ d ∣ w), Wt d w 0 * Mstar r (D * k') (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfreq) (by positivity)
    _ = 2 / (period (2 * s) : ℝ) * (5 ^ s * F * ∑ w ∈ (range (10 ^ d)).filter
          (fun w => 5 ^ d ∣ w), Wt d w 0 * ∑ k' ∈ (Icc 1 (M * 5 ^ b)).filter (fun k' => ¬ 5 ∣ k'),
            min X ((Pl : ℝ) / (2 * k')) * Mstar r (D * k') (ι * (w / 5 ^ d)) ((w : ℝ) / 10 ^ d)) := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        apply Finset.sum_congr rfl; intro k' _
        ring
    _ ≤ 2 / (period (2 * s) : ℝ) * (5 ^ s * F * ∑ w ∈ (range (10 ^ d)).filter
          (fun w => 5 ^ d ∣ w), Wt d w 0 * Ib) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_range] at hw
        apply mul_le_mul_of_nonneg_left _ (Wt_nonneg _ _ _)
        have ht := t_shift_mem (t := 0) hw.1 le_rfl (by norm_num)
        rw [add_zero] at ht
        exact hinner _ _ ht.1 ht.2
    _ = 2 / (period (2 * s) : ℝ) * 5 ^ s * F * Sw' * Ib := by
        rw [hSw', ← Finset.sum_mul]; ring
    _ ≤ 2 / (5 ^ d * Pl) * 5 ^ s * (10 ^ 11 * lam ^ d) * h₀ ^ d * Ib := by
        rw [hP']
        have hIb0 : 0 ≤ Ib := by positivity
        apply mul_le_mul_of_nonneg_right _ hIb0
        apply mul_le_mul _ hSwle hSw0 (by positivity)
        exact mul_le_mul_of_nonneg_left hFr (by positivity)
    _ ≤ _ := conductor_algebra hη hρ hh0 hh0ρ hCρ hPl0 hg1 hs hbr (by omega)

/-! ### Small conductors -/

lemma norm_Phi_le (j k : ℕ) (hj : 1 ≤ j) : ‖Phi j k‖ ≤ fib j 0 := by
  unfold Phi
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex, card_phiSet hj]

/-- **Small conductors** (`5^s ∣ k`). -/
lemma small_term_le {η ρ : ℝ} (hη : 1 ≤ η) (hρ : 0 < ρ) (hg1 : lam * ρ ≤ 5 * η)
    (hlr : lam ≤ 5 * ρ) {s ℓ A L : ℕ} (hs : 1 ≤ s) (hℓ1 : s - 1 ≤ ℓ) :
    2 / period (2 * s) * ∑ k' ∈ Icc 1 (period (2 * s) / 2 / 5 ^ s),
        ‖Gsum (period (2 * s)) A L (5 ^ s * k')‖ * ‖Phi (2 * s) (5 ^ s * k')‖ ≤
      2 * 10 ^ 11 * (1 + 2 * s) * (5 * η) ^ s * (lam * ρ / (5 * η)) ^ (2 * s - 1 - ℓ) := by
  set P := period (2 * s) with hP
  have hP0 : (0 : ℝ) < P := by exact_mod_cast period_pos _
  have hlam := lam_pos
  set g := lam * ρ / (5 * η) with hg
  have hg0 : 0 < g := by positivity
  have hg1' : g ≤ 1 := by rw [hg, div_le_one (by positivity)]; exact hg1
  set N := P / 2 / 5 ^ s with hN
  have hN' : N = 2 * 5 ^ (2 * s - 1 - s) := half_period_div (by omega)
  have hN5 : N ≤ 5 ^ (2 * s) := by
    rw [hN']
    calc 2 * 5 ^ (2 * s - 1 - s) ≤ 5 * 5 ^ (2 * s - 1 - s) := by omega
      _ = 5 ^ (2 * s - 1 - s + 1) := by ring
      _ ≤ 5 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set E := (fib (2 * s) 0 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ k' ∈ Icc 1 N, ‖Gsum P A L (5 ^ s * k')‖ * ‖Phi (2 * s) (5 ^ s * k')‖ ≤
      P / (2 * 5 ^ s) * E * (1 / k') := by
    intro k' hk'
    rw [Finset.mem_Icc] at hk'
    have h2 : 2 * (5 ^ s * k') ≤ P := by
      have h3 : 5 ^ s * k' ≤ P / 2 := by
        calc 5 ^ s * k' ≤ 5 ^ s * N := Nat.mul_le_mul_left _ hk'.2
          _ ≤ P / 2 := Nat.mul_div_le _ _
      have : P % 2 = 0 := by rw [hP, period_two_mul_eq]; omega
      omega
    have hG := norm_Gsum_le (A := A) (L := L)
      (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))) h2
    have hΦ := norm_Phi_le (2 * s) (5 ^ s * k') (by omega)
    have hk0 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
    calc ‖Gsum P A L (5 ^ s * k')‖ * ‖Phi (2 * s) (5 ^ s * k')‖
        ≤ (P / (2 * ((5 ^ s * k' : ℕ) : ℝ))) * E :=
          mul_le_mul hG hΦ (norm_nonneg _) (by positivity)
      _ = P / (2 * 5 ^ s) * E * (1 / k') := by push_cast; field_simp
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hharm := sum_Icc_inv_le hN5
  -- `E/5^s ≤ 10^11 (5η)^s g^x`
  have hEb : E / 5 ^ s ≤ 10 ^ 11 * ((5 * η) ^ s * g ^ (2 * s - 1 - ℓ)) := by
    have h1 : E ≤ 10 ^ 11 * lam ^ (2 * s) := fib_le _ _
    have h2 : lam ^ (2 * s) / 5 ^ s ≤ (lam * ρ) ^ s := by
      rw [pow_mul, ← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by norm_num), sq]
      nlinarith
    have h3 : (lam * ρ) ^ s ≤ (5 * η) ^ s * g ^ (2 * s - 1 - ℓ) := by
      have : lam * ρ = 5 * η * g := by rw [hg]; field_simp
      rw [this, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one hg0.le hg1' (by omega)
    calc E / 5 ^ s ≤ 10 ^ 11 * lam ^ (2 * s) / 5 ^ s :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 10 ^ 11 * (lam ^ (2 * s) / 5 ^ s) := by ring
      _ ≤ 10 ^ 11 * ((5 * η) ^ s * g ^ (2 * s - 1 - ℓ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)
  have hpoly : (1 + 2 * ((2 * s : ℕ) : ℝ)) ≤ 2 * (1 + 2 * s) := by push_cast; linarith
  calc 2 / (P : ℝ) * ∑ k' ∈ Icc 1 N, ‖Gsum P A L (5 ^ s * k')‖ * ‖Phi (2 * s) (5 ^ s * k')‖
      ≤ 2 / (P : ℝ) * (P / (2 * 5 ^ s) * E * ∑ k' ∈ Icc 1 N, (1 : ℝ) / k') :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = E / 5 ^ s * ∑ k' ∈ Icc 1 N, (1 : ℝ) / k' := by field_simp
    _ ≤ 10 ^ 11 * ((5 * η) ^ s * g ^ (2 * s - 1 - ℓ)) * (1 + 2 * ((2 * s : ℕ) : ℝ)) :=
        mul_le_mul hEb hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 10 ^ 11 * ((5 * η) ^ s * g ^ (2 * s - 1 - ℓ)) * (2 * (1 + 2 * s)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 2 * 10 ^ 11 * (1 + 2 * s) * (5 * η) ^ s * g ^ (2 * s - 1 - ℓ) := by ring

/-! ### Proposition 2.7 -/

/-- **Proposition 2.7.** Under Certificates 2–4, with `j = 2s`, `X ≤ 5^ℓ` and
`s - 1 ≤ ℓ ≤ 2s - 1`, the Fourier error term is at most
`K (1 + 2s)^5 (5η)^s g^(2s - 1 - ℓ)`, where `g = λρ/(5η)`. -/
theorem error_le {C η Cρ ρ h₀ : ℝ} (hA : CertAffine C η) (hR : CertRho Cρ ρ) (hH : CertH0 h₀)
    (hC1 : 1 ≤ C) (hC8 : C ≤ 8) (hη : 1 ≤ η) (hρ : 0 < ρ) (hCρ : 0 ≤ Cρ) (hh0 : 0 ≤ h₀)
    (hh0ρ : h₀ ≤ ρ) (hg1 : lam * ρ ≤ 5 * η) (hlr : lam ≤ 5 * ρ)
    {s ℓ A L : ℕ} {X : ℝ} (hs : 1 ≤ s) (hℓ1 : s - 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * s - 1)
    (hLX : (L : ℝ) ≤ X) (hX : X ≤ 5 ^ ℓ) (hX0 : 0 ≤ X) :
    2 / period (2 * s) * ∑ k ∈ Icc 1 (period (2 * s) / 2),
        ‖Gsum (period (2 * s)) A L k‖ * ‖Phi (2 * s) k‖ ≤
      (1280 * 10 ^ 22 * Cρ + 2 * 10 ^ 11) * (1 + 2 * s) ^ 5 * (5 * η) ^ s *
        (lam * ρ / (5 * η)) ^ (2 * s - 1 - ℓ) := by
  set g := lam * ρ / (5 * η) with hg
  have hlam := lam_pos
  have hg0 : 0 < g := by positivity
  set Z := (5 * η) ^ s * g ^ (2 * s - 1 - ℓ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  rw [sum_Icc_five_split _ _ s, mul_add, Finset.mul_sum]
  have hbig : ∀ d ∈ range s, 2 / (period (2 * s) : ℝ) *
      ∑ k' ∈ (Icc 1 (period (2 * s) / 2 / 5 ^ d)).filter (fun k' => ¬ 5 ∣ k'),
        ‖Gsum (period (2 * s)) A L (5 ^ d * k')‖ * ‖Phi (2 * s) (5 ^ d * k')‖ ≤
      1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * Z := by
    intro d hd
    have := big_term_le hA hR hH hC1 hC8 hη hρ hCρ hh0 hh0ρ hg1 (A := A) (L := L)
      (Finset.mem_range.1 hd) hℓ1 hℓ2 hLX hX hX0
    rw [hZ, ← mul_assoc]
    exact this
  have hsmall := small_term_le (A := A) (L := L) hη hρ hg1 hlr hs hℓ1 (ℓ := ℓ)
  have hs' : (s : ℝ) ≤ 1 + 2 * s := by linarith
  have h1 : (1 : ℝ) ≤ 1 + 2 * s := by linarith
  calc ∑ d ∈ range s, 2 / (period (2 * s) : ℝ) *
        ∑ k' ∈ (Icc 1 (period (2 * s) / 2 / 5 ^ d)).filter (fun k' => ¬ 5 ∣ k'),
          ‖Gsum (period (2 * s)) A L (5 ^ d * k')‖ * ‖Phi (2 * s) (5 ^ d * k')‖ +
        2 / (period (2 * s) : ℝ) * ∑ k' ∈ Icc 1 (period (2 * s) / 2 / 5 ^ s),
          ‖Gsum (period (2 * s)) A L (5 ^ s * k')‖ * ‖Phi (2 * s) (5 ^ s * k')‖
      ≤ ∑ _d ∈ range s, 1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * Z +
          2 * 10 ^ 11 * (1 + 2 * s) * Z := by
        apply add_le_add (Finset.sum_le_sum hbig)
        rw [hZ, ← mul_assoc]; exact hsmall
    _ = s * (1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * Z) + 2 * 10 ^ 11 * (1 + 2 * s) * Z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + 2 * s) * (1280 * 10 ^ 22 * Cρ * (1 + 2 * s) ^ 4 * Z) +
          2 * 10 ^ 11 * (1 + 2 * s) ^ 5 * Z := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hs' (by positivity)
        · apply mul_le_mul_of_nonneg_right _ hZ0
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc (1 + 2 * (s : ℝ)) = (1 + 2 * s) ^ 1 := (pow_one _).symm
            _ ≤ (1 + 2 * s) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    _ = (1280 * 10 ^ 22 * Cρ + 2 * 10 ^ 11) * (1 + 2 * s) ^ 5 * Z := by ring
    _ = _ := by rw [hZ]; ring

end ZeroFreePowers
