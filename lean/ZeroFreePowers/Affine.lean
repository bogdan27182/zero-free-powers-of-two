import ZeroFreePowers.CharSum

/-!
# Affine sums, the continuation lemma and averaging (Section 2.5)

* `Faff m v α β t`, the paper's `F_m(v, α₀, β, t)`.
* `CertAffine C η`: the statement of Certificate 4, `F_m ≤ C η^m` for all `m` and all parameters
  with `5 ∤ β` and `0 ≤ t < 1`.
* `Mstar_extend` (**Lemma 2.4**): `M*_(w+m)(u,c,t) ≤ C η^m M*_w(u,c,t)` for `m ≤ w`, under
  Certificate 4.
* `Mstar_le_of_le` (**Corollary 2.5**): `M*_r ≤ 320 (1+r)^3 η^(r-b) M*_b` for `b ≤ r`.
* `sum_Mstar_le` (**Lemma 2.6**, averaging): `∑_{u unit mod 5^b} M*_b(u,c,t) ≤ E_b ∑_z W_b(z,t)`.
-/

namespace ZeroFreePowers

open Finset

/-- The paper's affine sums `F_m(v, α₀, β, t)`. -/
noncomputable def Faff (m : ℕ) (v α β : ℤ) (t : ℝ) : ℝ :=
  ∑ a ∈ (zfw m).filter (fun a : ℕ => (a : ℤ) ≡ v [ZMOD 2 ^ m]),
    ∑ z ∈ (range (10 ^ m)).filter (fun z : ℕ => (z : ℤ) ≡ α - β * a [ZMOD 5 ^ m]), Wt m z t

/-- **The statement of Certificate 4** (affine sums). -/
def CertAffine (C η : ℝ) : Prop :=
  ∀ (m : ℕ) (v α β : ℤ) (t : ℝ), ¬ (5 : ℤ) ∣ β → 0 ≤ t → t < 1 → Faff m v α β t ≤ C * η ^ m

/-- `∑_{z < 10^m} W_m(z, t)`, the paper's `(L^m 1)(t)`. -/
noncomputable def Wsum (m : ℕ) (t : ℝ) : ℝ := ∑ z ∈ range (10 ^ m), Wt m z t

/-- **The statement of Certificate 2** (`L¹` norm). -/
def CertRho (C ρ : ℝ) : Prop := ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t < 1 → Wsum m t ≤ C * ρ ^ m

lemma Wsum_nonneg (m : ℕ) (t : ℝ) : 0 ≤ Wsum m t :=
  Finset.sum_nonneg fun _ _ => Wt_nonneg _ _ _

lemma t_shift_mem {w z₁ : ℕ} {t : ℝ} (hz : z₁ < 10 ^ w) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ (z₁ + t) / 10 ^ w ∧ (z₁ + t) / 10 ^ w < 1 := by
  have hpos : (0 : ℝ) < 10 ^ w := by positivity
  refine ⟨div_nonneg (by positivity) hpos.le, ?_⟩
  rw [div_lt_one hpos]
  have : (z₁ : ℝ) + 1 ≤ 10 ^ w := by exact_mod_cast hz
  linarith

/-! ### The congruence of the continuation step -/

/-- Over a low block `(a₁, z₁)` satisfying the condition modulo `5^w`, the condition modulo
`5^(w+m)` forces `z₂ ≡ α₀ - β a₂ (mod 5^m)`, with `β = u ā₁²` prime to 5. -/
lemma extend_congr {w m u c a₁ z₁ : ℕ} (hmw : m ≤ w) (hu : ¬ 5 ∣ u) (ha : ¬ 5 ∣ a₁)
    (hlow : (z₁ + c) * a₁ ≡ u [MOD 5 ^ w]) :
    ∃ α β : ℤ, ¬ (5 : ℤ) ∣ β ∧ ∀ a₂ z₂ : ℕ,
      (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)] →
        (z₂ : ℤ) ≡ α - β * a₂ [ZMOD 5 ^ m] := by
  obtain ⟨ab, hab⟩ := exists_mul_modEq_one (e := a₁) (M := 5 ^ (m + 1))
    (Nat.one_le_pow _ _ (by norm_num)) (coprime_five_pow ha _)
  obtain ⟨ι, hι⟩ := exists_mul_modEq_one (e := 2 ^ w) (M := 5 ^ (m + 1))
    (Nat.one_le_pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have hE : (5 : ℤ) ^ w ∣ (((z₁ + c) * a₁ : ℕ) : ℤ) - u := by
    have h := (Int.natCast_modEq_iff.2 hlow).symm.dvd
    push_cast at h ⊢
    exact h
  obtain ⟨e, he⟩ := hE
  refine ⟨-(ι * e * ab), u * ab * ab, ?_, ?_⟩
  · intro h5
    apply hu
    have h0 : (((u * ab * ab : ℕ) : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 (by exact_mod_cast h5)
    have Hab5 : (a₁ : ZMod 5) * ab = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hab.of_dvd (dvd_pow_self 5 (by omega)))
      push_cast at this
      exact this
    have : (u : ZMod 5) = 0 := by
      push_cast at h0
      linear_combination (a₁ : ZMod 5) ^ 2 * h0 - (u : ZMod 5) * ((a₁ : ZMod 5) * ab + 1) * Hab5
    exact (ZMod.natCast_eq_zero_iff u 5).1 this
  · intro a₂ z₂ hcond
    have hc := (Int.natCast_modEq_iff.2 hcond).symm.dvd
    push_cast at hc
    have hY : (5 : ℤ) ^ m ∣ e + 2 ^ w * ((z₁ + c) * a₂ + z₂ * a₁) + 2 ^ w * 10 ^ w * z₂ * a₂ := by
      have expand : ((z₁ : ℤ) + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) - u =
          5 ^ w * (e + 2 ^ w * ((z₁ + c) * a₂ + z₂ * a₁) + 2 ^ w * 10 ^ w * z₂ * a₂) := by
        push_cast at he
        rw [show (10 : ℤ) ^ w = 2 ^ w * 5 ^ w by rw [← mul_pow]; norm_num]
        linear_combination he
      rw [expand, pow_add] at hc
      exact (mul_dvd_mul_iff_left (by positivity)).1 hc
    have H0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e + 2 ^ w * (((z₁ : ℤ) + c) * a₂ +
      (z₂ : ℤ) * a₁) + 2 ^ w * 10 ^ w * (z₂ : ℤ) * a₂) (5 ^ m)).2 (by push_cast; exact hY)
    push_cast at H0
    rw [show ((5 : ℤ) ^ m) = ((5 ^ m : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
    have H10 : (10 : ZMod (5 ^ m)) ^ w = 0 := by
      have := (ZMod.natCast_eq_zero_iff (10 ^ w) (5 ^ m)).2
        ((pow_dvd_pow 5 hmw).trans (pow_dvd_pow_of_dvd (by norm_num) w))
      push_cast at this
      exact this
    have H5 : (5 : ZMod (5 ^ m)) ^ w = 0 := by
      have := (ZMod.natCast_eq_zero_iff (5 ^ w) (5 ^ m)).2 (pow_dvd_pow 5 hmw)
      push_cast at this
      exact this
    have Hab : (a₁ : ZMod (5 ^ m)) * ab = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ (5 ^ m)).2
        (hab.of_dvd (pow_dvd_pow 5 (Nat.le_succ m)))
      push_cast at this
      exact this
    have Hι : (2 : ZMod (5 ^ m)) ^ w * ι = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ (5 ^ m)).2
        (hι.of_dvd (pow_dvd_pow 5 (Nat.le_succ m)))
      push_cast at this
      exact this
    have HE : ((z₁ : ZMod (5 ^ m)) + c) * a₁ = u + 5 ^ w * e := by
      have := congrArg (fun x : ℤ => (x : ZMod (5 ^ m))) he
      push_cast at this
      linear_combination this
    have H1 : (e : ZMod (5 ^ m)) + 2 ^ w * ((z₁ + c) * a₂ + z₂ * a₁) = 0 := by
      linear_combination H0 - (2 : ZMod (5 ^ m)) ^ w * z₂ * a₂ * H10
    push_cast
    linear_combination (ι : ZMod (5 ^ m)) * ab * H1 -
      ((ab : ZMod (5 ^ m)) * (z₁ + c) * a₂ + ab * a₁ * z₂) * Hι +
      (-(z₂ : ZMod (5 ^ m)) + ab * (z₁ + c) * a₂) * Hab - (ab : ZMod (5 ^ m)) ^ 2 * a₂ * HE -
      (ab : ZMod (5 ^ m)) ^ 2 * a₂ * e * H5

/-! ### Lemma 2.4 -/

lemma low_of_cond {w m u c a₁ z₁ a₂ z₂ : ℕ}
    (h : (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)]) :
    (z₁ + c) * a₁ ≡ u [MOD 5 ^ w] := by
  have h1 := h.of_dvd (pow_dvd_pow 5 (Nat.le_add_right w m))
  refine Nat.ModEq.trans ?_ h1
  have : (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) =
      (z₁ + c) * a₁ + 5 ^ w * (2 ^ w * (z₂ * a₁ + (z₁ + c) * a₂ + 10 ^ w * z₂ * a₂)) := by
    rw [show (10 : ℕ) ^ w = 2 ^ w * 5 ^ w by rw [← mul_pow]; norm_num]; ring
  rw [this]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

/-- **Lemma 2.4** (continuation), under Certificate 4. -/
theorem Mstar_extend {C η : ℝ} (hcert : CertAffine C η)
    {w m u c : ℕ} (hw : 1 ≤ w) (hmw : m ≤ w) (hu : ¬ 5 ∣ u) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Mstar (w + m) u c t ≤ C * η ^ m * Mstar w u c t := by
  unfold Mstar
  rw [sum_Sw_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a₁ ha₁
  have ha5 := not_five_dvd_of_mem_Sw hw ha₁
  -- expand the sums over `z = z₁ + 10^w z₂`
  have hexp : ∀ a₂ : ℕ, ∑ z ∈ (range (10 ^ (w + m))).filter
      (fun z => (z + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)]), Wt (w + m) z t =
      ∑ z₁ ∈ range (10 ^ w), ∑ z₂ ∈ range (10 ^ m),
        if (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u [MOD 5 ^ (w + m)] then
          Wt w z₁ t * Wt m z₂ ((z₁ + t) / 10 ^ w) else 0 := by
    intro a₂
    rw [Finset.sum_filter, sum_range_ten_pow_add]
    apply Finset.sum_congr rfl
    intro z₁ _
    apply Finset.sum_congr rfl
    intro z₂ _
    rw [Wt_add]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z₁ hz₁
  rw [Finset.mem_range] at hz₁
  obtain ⟨ht0', ht1'⟩ := t_shift_mem hz₁ ht0 ht1
  split_ifs with hlow
  · obtain ⟨α, β, hβ, hcongr⟩ := extend_congr hmw hu ha5 hlow
    have hF := hcert m (kappa w m a₁) α β ((z₁ + t) / 10 ^ w) hβ ht0' ht1'
    calc ∑ a₂ ∈ (zfw m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]),
          ∑ z₂ ∈ range (10 ^ m), (if (z₁ + 10 ^ w * z₂ + c) * (a₁ + 10 ^ w * a₂) ≡ u
            [MOD 5 ^ (w + m)] then Wt w z₁ t * Wt m z₂ ((z₁ + t) / 10 ^ w) else 0)
        ≤ ∑ a₂ ∈ (zfw m).filter (fun a₂ : ℕ => (a₂ : ℤ) ≡ kappa w m a₁ [ZMOD 2 ^ m]),
            Wt w z₁ t * ∑ z₂ ∈ (range (10 ^ m)).filter
              (fun z₂ : ℕ => (z₂ : ℤ) ≡ α - β * a₂ [ZMOD 5 ^ m]),
                Wt m z₂ ((z₁ + t) / 10 ^ w) := by
          apply Finset.sum_le_sum
          intro a₂ _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_le_sum
          intro z₂ _
          split_ifs with h1 h2
          · exact le_refl _
          · exact absurd (hcongr a₂ z₂ h1) h2
          · exact mul_nonneg (Wt_nonneg _ _ _) (Wt_nonneg _ _ _)
          · exact le_refl _
      _ = Wt w z₁ t * Faff m (kappa w m a₁) α β ((z₁ + t) / 10 ^ w) := by
          rw [Faff, Finset.mul_sum]
      _ ≤ Wt w z₁ t * (C * η ^ m) := mul_le_mul_of_nonneg_left hF (Wt_nonneg _ _ _)
      _ = C * η ^ m * Wt w z₁ t := by ring
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro a₂ _
    apply Finset.sum_eq_zero
    intro z₂ _
    rw [if_neg]
    exact fun h => hlow (low_of_cond h)

/-! ### Corollary 2.5 -/

lemma Mstar_extend_pow {C η : ℝ} (hcert : CertAffine C η) (hC : 1 ≤ C) (hη : 1 ≤ η)
    {u c : ℕ} (hu : ¬ 5 ∣ u) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ n r b : ℕ, 1 ≤ b → b ≤ r → r ≤ 2 ^ n * b →
      Mstar r u c t ≤ C ^ n * η ^ (r - b) * Mstar b u c t := by
  intro n
  induction n with
  | zero =>
    intro r b _ hbr hr
    have : r = b := by simp at hr; omega
    subst this
    simp
  | succ n ih =>
    intro r b hb hbr hr
    by_cases hsmall : r ≤ 2 ^ n * b
    · calc Mstar r u c t ≤ C ^ n * η ^ (r - b) * Mstar b u c t := ih r b hb hbr hsmall
        _ ≤ C ^ (n + 1) * η ^ (r - b) * Mstar b u c t := by
          apply mul_le_mul_of_nonneg_right _ (Mstar_nonneg _ _ _ _)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ hC (by omega)
    · set r' := max b (r - r / 2) with hr'
      have hr'b : b ≤ r' := le_max_left _ _
      have hr'r : r' ≤ r := max_le hbr (by omega)
      have hr'2 : r' ≤ 2 ^ n * b := by
        have h1 : b ≤ 2 ^ n * b := Nat.le_mul_of_pos_left b (by positivity)
        have h2 : r - r / 2 ≤ 2 ^ n * b := by
          rw [pow_succ] at hr
          have : r ≤ 2 * (2 ^ n * b) := by linarith [hr]
          omega
        exact max_le h1 h2
      have hstep := Mstar_extend (u := u) (c := c) hcert
        (w := r') (m := r - r') (by omega) (by omega) hu ht0 ht1
      rw [show r' + (r - r') = r by omega] at hstep
      have hih := ih r' b hb hr'b hr'2
      calc Mstar r u c t ≤ C * η ^ (r - r') * Mstar r' u c t := hstep
        _ ≤ C * η ^ (r - r') * (C ^ n * η ^ (r' - b) * Mstar b u c t) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        _ = C ^ (n + 1) * η ^ (r - b) * Mstar b u c t := by
          rw [show r - b = (r - r') + (r' - b) by omega, pow_add, pow_succ]
          ring

lemma Mstar_zero (u c : ℕ) (t : ℝ) : Mstar 0 u c t = 1 := by
  unfold Mstar
  rw [show Sw 0 = {0} by decide]
  simp [Nat.ModEq, Wt_zero, Nat.mod_one]

lemma Mstar_one_le (u c : ℕ) (t : ℝ) : Mstar 1 u c t ≤ 40 := by
  unfold Mstar
  have hcard : (Sw 1).card = 4 := by decide
  calc ∑ a ∈ Sw 1, ∑ z ∈ (range (10 ^ 1)).filter (fun z => (z + c) * a ≡ u [MOD 5 ^ 1]),
        Wt 1 z t ≤ ∑ a ∈ Sw 1, ∑ z ∈ range (10 ^ 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Wt_nonneg _ _ _)).trans ?_
        exact Finset.sum_le_sum fun z _ => Wt_le_one _ _ _
    _ = 40 := by simp [hcard]; norm_num

/-- **Corollary 2.5.** Under Certificate 4 with `1 ≤ C ≤ 8` and `η ≥ 1`, for `b ≤ r`,
`M*_r(u,c,t) ≤ 320 (1+r)^3 η^(r-b) M*_b(u,c,t)`. -/
theorem Mstar_le_of_le {C η : ℝ} (hcert : CertAffine C η) (hC : 1 ≤ C) (hC8 : C ≤ 8)
    (hη : 1 ≤ η) {r b u c : ℕ} (hbr : b ≤ r) (hu : ¬ 5 ∣ u) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Mstar r u c t ≤ 320 * (1 + r) ^ 3 * η ^ (r - b) * Mstar b u c t := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : b = 0 := by omega
    subst this
    have := Mstar_nonneg 0 u c t
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, one_pow, tsub_zero]
    nlinarith
  -- the doubling count `n` with `r ≤ 2^n ≤ 2r`
  set n := Nat.log 2 r + 1 with hn
  have h2n : r < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) r
  have h2n' : 2 ^ n ≤ 2 * r := by
    rw [hn, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hCn : C ^ n ≤ 8 * (1 + r) ^ 3 := by
    calc C ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by linarith) hC8 n
      _ = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * r : ℝ) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast h2n'
      _ ≤ 8 * (1 + r) ^ 3 := by
          have : (2 * r : ℝ) ^ 3 = 8 * (r : ℝ) ^ 3 := by ring
          rw [this]
          have : (r : ℝ) ^ 3 ≤ (1 + r) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          linarith
  have hM0 := Mstar_nonneg b u c t
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- from width one
    have h1 := Mstar_extend_pow (c := c) hcert hC hη hu ht0 ht1 n r 1 le_rfl (by omega)
      (by rw [mul_one]; exact h2n.le)
    have h40 := Mstar_one_le u c t
    rw [Mstar_zero, mul_one]
    calc Mstar r u c t ≤ C ^ n * η ^ (r - 1) * Mstar 1 u c t := h1
      _ ≤ (8 * (1 + r) ^ 3) * η ^ (r - 1) * 40 := by
          apply mul_le_mul _ h40 (Mstar_nonneg _ _ _ _) (by positivity)
          exact mul_le_mul_of_nonneg_right hCn (by positivity)
      _ ≤ 320 * (1 + r) ^ 3 * η ^ (r - 0) := by
          have : η ^ (r - 1) ≤ η ^ (r - 0) := pow_le_pow_right₀ hη (by omega)
          have h0 : (0 : ℝ) ≤ (1 + r) ^ 3 := by positivity
          nlinarith
  · have h1 := Mstar_extend_pow (c := c) hcert hC hη hu ht0 ht1 n r b hb hbr
      (by nlinarith)
    calc Mstar r u c t ≤ C ^ n * η ^ (r - b) * Mstar b u c t := h1
      _ ≤ (8 * (1 + r) ^ 3) * η ^ (r - b) * Mstar b u c t := by
          apply mul_le_mul_of_nonneg_right _ hM0
          exact mul_le_mul_of_nonneg_right hCn (by positivity)
      _ ≤ 320 * (1 + r) ^ 3 * η ^ (r - b) * Mstar b u c t := by
          apply mul_le_mul_of_nonneg_right _ hM0
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ (1 + r) ^ 3 := by positivity
          linarith

/-! ### Lemma 2.6 (averaging) -/

/-- **Lemma 2.6.** `∑_{u unit mod 5^b} M*_b(u,c,t) ≤ |𝒮_b| ∑_{z<10^b} W_b(z,t)`. -/
theorem sum_Mstar_le (b c : ℕ) (t : ℝ) :
    ∑ u ∈ (range (5 ^ b)).filter (fun u => Nat.Coprime u (5 ^ b)), Mstar b u c t ≤
      (Sw b).card * Wsum b t := by
  unfold Mstar Wsum
  set U := (range (5 ^ b)).filter (fun u => Nat.Coprime u (5 ^ b)) with hU
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Nat.cast_one, one_mul]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : U.filter (fun u => (z + c) * a ≡ u [MOD 5 ^ b]) ⊆ {(z + c) * a % 5 ^ b} := by
    intro u hu
    simp only [hU, Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_singleton]
    have := hu.2
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hu.1.1]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  calc ((U.filter (fun u => (z + c) * a ≡ u [MOD 5 ^ b])).card : ℝ) * Wt b z t
      ≤ 1 * Wt b z t := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Wt_nonneg _ _ _)
    _ = Wt b z t := one_mul _

end ZeroFreePowers
