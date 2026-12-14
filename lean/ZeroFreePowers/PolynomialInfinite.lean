import ZeroFreePowers.Polynomial

/-!
# Theorem 5.1, the infinite case

If `d ≥ 1`, `100 ∤ d`, and not (`4 ∤ d` and `5^37 ∣ d`), then no fixed number of trailing digits
forces a zero in `2^(4 a^d + r)`: for every `K` there are arbitrarily large `a` and some
`r ≤ 3` for which the last `K` digits of `2^(4 a^d + r)` are all nonzero.

Put `s = 1 + ν₅(d)`. The residues `a^d mod 5^N` fill a whole class modulo `5^s`: the class of
`1` when `4 ∣ d`, and the class of `-1` when `4 ∤ d` (`exists_pow_modEq_one`,
`exists_pow_modEq_neg_one`). Inside that class the first `s + 1` digits of `2^(4u + r)` are
those of `2^7 = 128` (`4 ∣ d`, `r = 3`, `s ≤ 2`) or of the zero-free 38-digit ending of center
`-1` (`r = 0`, `s ≤ 37`), and each further digit can be chosen nonzero (`lift_step`).
-/

namespace ZeroFreePowers

/-! ### Powers of a principal unit hit every lift -/

/-- If `ν₅(g - 1) = v ≥ 1`, then the powers `g^y`, `y < 5^m`, run through every residue
modulo `5^(v+m)` that is `≡ 1 (mod 5^v)`. -/
lemma exists_pow_modEq {g v m w : ℕ} (hg : 1 < g) (h5 : 5 ∣ g - 1)
    (hv : padicValNat 5 (g - 1) = v) (hv1 : 1 ≤ v) (hw : w ≡ 1 [MOD 5 ^ v]) :
    ∃ y, y < 5 ^ m ∧ g ^ y ≡ w [MOD 5 ^ (v + m)] := by
  classical
  set N := 5 ^ (v + m) with hN
  have hNpos : 0 < N := by positivity
  have hVpos : 1 < 5 ^ v := Nat.one_lt_pow (by omega) (by norm_num)
  have hcop5 : Nat.Coprime 5 g := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (by omega)
  set f := fun y => g ^ y % N with hf
  have key : ∀ y y', y < 5 ^ m → y' < 5 ^ m → y' ≤ y → f y = f y' → y = y' := by
    intro y y' hy hy' hle h
    have h' : g ^ y' * g ^ (y - y') ≡ g ^ y' * 1 [MOD N] := by
      rw [mul_one, ← pow_add, show y' + (y - y') = y by omega]
      exact h
    have h1 := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow (v + m) y' hcop5) h'
    have hdvd := (pow_modEq_one_iff hg h5 hv).1 h1
    by_contra hne
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinj : Set.InjOn f ↑(Finset.range (5 ^ m)) := by
    intro y hy y' hy' h
    simp only [Finset.coe_range, Set.mem_Iio] at hy hy'
    rcases le_total y' y with hle | hle
    · exact key y y' hy hy' hle h
    · exact (key y' y hy' hy hle h.symm).symm
  set S := (Finset.range N).filter (fun x => x % 5 ^ v = 1) with hS
  have hsub : (Finset.range (5 ^ m)).image f ⊆ S := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hNpos, ?_⟩
    have h1 := (pow_modEq_one_iff (m := 0) (t := y) hg h5 hv).2 (by simp)
    rw [add_zero] at h1
    unfold Nat.ModEq at h1
    show g ^ y % N % 5 ^ v = 1
    rw [hN, Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega)), h1, Nat.mod_eq_of_lt hVpos]
  have hcardS : S.card ≤ 5 ^ m := by
    have := Finset.card_le_card_of_injOn (fun x => x / 5 ^ v) (t := Finset.range (5 ^ m))
      (s := S) ?_ ?_
    · simpa using this
    · intro x hx
      simp only [hS, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]
      exact hx.1
    · intro x hx x' hx' h
      simp only [hS, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hx'
      have e1 := Nat.div_add_mod x (5 ^ v)
      have e2 := Nat.div_add_mod x' (5 ^ v)
      simp only at h
      rw [hx.2, h] at e1
      rw [hx'.2] at e2
      omega
  have hcardI : ((Finset.range (5 ^ m)).image f).card = 5 ^ m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcardI]; exact hcardS)
  have hmem : w % N ∈ (Finset.range (5 ^ m)).image f := by
    rw [heq]
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hNpos, ?_⟩
    rw [hN, Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega))]
    unfold Nat.ModEq at hw
    rw [hw, Nat.mod_eq_of_lt hVpos]
  obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 hmem
  exact ⟨y, by simpa using hy, hfy⟩

/-- Exponents congruent modulo `5^m` give powers congruent modulo `5^(v+m)`. -/
lemma pow_congr_mod {g v m A B : ℕ} (hg : 1 < g) (h5 : 5 ∣ g - 1)
    (hv : padicValNat 5 (g - 1) = v) (h : A ≡ B [MOD 5 ^ m]) :
    g ^ A ≡ g ^ B [MOD 5 ^ (v + m)] := by
  wlog hle : B ≤ A generalizing A B
  · exact (this h.symm (by omega)).symm
  have hd : 5 ^ m ∣ A - B := (Nat.modEq_iff_dvd' hle).1 h.symm
  have h1 := (pow_modEq_one_iff (t := A - B) hg h5 hv).2 hd
  calc g ^ A = g ^ B * g ^ (A - B) := by rw [← pow_add]; congr 1; omega
    _ ≡ g ^ B * 1 [MOD 5 ^ (v + m)] := h1.mul_left _
    _ = g ^ B := mul_one _

lemma exists_inv_mod {e n : ℕ} (he : Nat.Coprime e (5 ^ n)) : ∃ x, e * x ≡ 1 [MOD 5 ^ n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Nat.ModEq]⟩
  · have h1 : 1 < 5 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
    obtain ⟨x, -, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime he h1
    exact ⟨x, by unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt h1]⟩

lemma padicValNat_five_six_sub_one : padicValNat 5 (6 - 1) = 1 := padicValNat.self (by norm_num)

/-! ### Which residues are `d`-th powers -/

/-- Every residue `≡ 1 (mod 5^s)`, `s = 1 + ν₅(d)`, is a `d`-th power modulo `5^N`. -/
lemma exists_pow_modEq_one {d N w : ℕ} (hd : d ≠ 0) (hN : 1 + padicValNat 5 d ≤ N)
    (hw : w ≡ 1 [MOD 5 ^ (1 + padicValNat 5 d)]) : ∃ b, b ^ d ≡ w [MOD 5 ^ N] := by
  set t := padicValNat 5 d with ht
  obtain ⟨e, he⟩ : 5 ^ t ∣ d := pow_padicValNat_dvd
  have he5 : ¬ 5 ∣ e := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := 5) hd
    rw [← ht, he, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have h6 := padicValNat_five_six_sub_one
  -- `w ≡ 6^y (mod 5^N)`
  have hw5 : w ≡ 1 [MOD 5 ^ 1] := hw.of_dvd (pow_dvd_pow 5 (by omega))
  obtain ⟨y, -, hy⟩ := exists_pow_modEq (g := 6) (m := N - 1) (by norm_num) (by norm_num) h6
    le_rfl hw5
  rw [show 1 + (N - 1) = N by omega] at hy
  -- `5^t ∣ y`, since `6^y ≡ 1 (mod 5^(1+t))`
  have hy1 : 6 ^ y ≡ 1 [MOD 5 ^ (1 + t)] := (hy.of_dvd (pow_dvd_pow 5 hN)).trans hw
  obtain ⟨y', hy'⟩ := (pow_modEq_one_iff (g := 6) (v := 1) (m := t) (by norm_num) (by norm_num)
    h6).1 hy1
  -- invert `e` modulo `5^(N-1)` and take `b = 6^(y' e⁻¹)`
  obtain ⟨einv, hinv⟩ := exists_inv_mod (e := e) (n := N - 1)
    (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 he5)))
  refine ⟨6 ^ (y' * einv), ?_⟩
  have hexp : y' * einv * d ≡ y [MOD 5 ^ (N - 1)] := by
    rw [he, hy', show y' * einv * (5 ^ t * e) = (5 ^ t * y') * (e * einv) by ring]
    have := hinv.mul_left (5 ^ t * y')
    rwa [mul_one] at this
  have hc := pow_congr_mod (g := 6) (v := 1) (m := N - 1) (by norm_num) (by norm_num) h6 hexp
  rw [show 1 + (N - 1) = N by omega] at hc
  rw [← pow_mul]
  exact hc.trans hy

lemma natCast_five_pow_sub_one {N s : ℕ} (hs : s ≤ N) :
    ((5 ^ N - 1 : ℕ) : ZMod (5 ^ s)) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 5 hs), zero_sub]

/-- For `4 ∤ d` there is `ζ` with `ζ^d ≡ -1 (mod 5^N)`: `ζ = -1` for odd `d`, and the fourth
root of unity `ζ = 2^(5^(N-1))` for `d ≡ 2 (mod 4)`. -/
lemma exists_root_neg_one {d N : ℕ} (hd4 : ¬ 4 ∣ d) (hN : 1 ≤ N) :
    ∃ ζ, ζ ^ d ≡ 5 ^ N - 1 [MOD 5 ^ N] := by
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
  · have hkodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | h
      · exact (hd4 ⟨j, by omega⟩).elim
      · exact h
    refine ⟨2 ^ (5 ^ (N - 1)), ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, natCast_five_pow_sub_one le_rfl]
    -- `ζ^2 ≡ -1 (mod 5^N)`
    have hdvd := neg_one_of_odd (e := 5 ^ (N - 1)) (Odd.pow (by decide))
    rw [v_eq (Nat.one_le_pow _ _ (by norm_num)), padicValNat.prime_pow,
      show 1 + (N - 1) = N by omega] at hdvd
    have hsq : ((2 ^ (5 ^ (N - 1)) : ℕ) : ZMod (5 ^ N)) ^ 2 = -1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      push_cast at this ⊢
      rw [← pow_mul, mul_comm]
      exact eq_neg_of_add_eq_zero_left this
    rw [Nat.cast_pow, show d = 2 * k by omega, pow_mul, hsq, hkodd.neg_one_pow]
  · refine ⟨5 ^ N - 1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, natCast_five_pow_sub_one le_rfl,
      hodd.neg_one_pow]

/-- For `4 ∤ d`, every residue `≡ -1 (mod 5^s)`, `s = 1 + ν₅(d)`, is a `d`-th power modulo
`5^N`. -/
lemma exists_pow_modEq_neg_one {d N u : ℕ} (hd : d ≠ 0) (hd4 : ¬ 4 ∣ d)
    (hN : 1 + padicValNat 5 d ≤ N) (hu : u + 1 ≡ 0 [MOD 5 ^ (1 + padicValNat 5 d)]) :
    ∃ a, a ^ d ≡ u [MOD 5 ^ N] := by
  obtain ⟨ζ, hζ⟩ := exists_root_neg_one (N := N) hd4 (by omega)
  have hw : (5 ^ N - 1) * u ≡ 1 [MOD 5 ^ (1 + padicValNat 5 d)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, natCast_five_pow_sub_one hN]
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hu
    push_cast at h2
    rw [eq_neg_of_add_eq_zero_left h2]
    simp
  obtain ⟨b, hb⟩ := exists_pow_modEq_one hd hN hw
  refine ⟨ζ * b, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff] at hζ hb ⊢
  rw [Nat.cast_pow, Nat.cast_mul, mul_pow, ← Nat.cast_pow, ← Nat.cast_pow, hζ, hb, Nat.cast_mul,
    natCast_five_pow_sub_one le_rfl]
  ring

/-! ### Extending a zero-free ending -/

/-- A zero-free ending of width `j` of `2^(4u + r)` extends to width `j + 1` after changing `u`
by a multiple of `5^(j-1)`: of the next digits of the five lifts, at most one is zero. -/
lemma lift_step {r u j : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ 4 * u + r)
    (hz : ZeroFreeWord j (2 ^ (4 * u + r) % 10 ^ j)) :
    ∃ t, t < 2 ∧ ZeroFreeWord (j + 1) (2 ^ (4 * (u + t * 5 ^ (j - 1)) + r) % 10 ^ (j + 1)) := by
  have hD := one_le_period j
  have h5 := five_dvd_two_pow_four_mul_sub_one (5 ^ (j - 1))
  have hv := padicValNat_period_sub_one hj
  have hexp : ∀ t, 4 * (u + t * 5 ^ (j - 1)) + r = (4 * u + r) + t * period j := fun t => by
    unfold period; ring
  have key : ∀ t, block j 1 (2 ^ ((4 * u + r) + t * period j)) ≠ 0 →
      ZeroFreeWord (j + 1) (2 ^ (4 * (u + t * 5 ^ (j - 1)) + r) % 10 ^ (j + 1)) := by
    intro t ht
    rw [hexp, zeroFreeWord_succ_top (Nat.mod_lt _ (by positivity))]
    constructor
    · rw [pow_succ, Nat.mod_mul_right_div_self]
      simpa [block] using ht
    · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega)), low_word_const hD h5 hv (by omega)]
      exact hz
  by_cases h0 : block j 1 (2 ^ ((4 * u + r) + 0 * period j)) = 0
  · refine ⟨1, by norm_num, key 1 fun h1 => ?_⟩
    have := block_injective (m := 1) hD h5 hv hn (by norm_num) (by norm_num) (h0.trans h1.symm)
    omega
  · exact ⟨0, by norm_num, key 0 h0⟩

/-- Iterating `lift_step`: a zero-free ending of width `j₀` extends to any width `K`, staying in
the class of `u₀` modulo `5^(j₀-1)`. -/
lemma exists_zero_free_ending {r u0 j0 K : ℕ} (hj0 : 1 ≤ j0)
    (hbase : ZeroFreeWord j0 (2 ^ (4 * u0 + r) % 10 ^ j0)) (hK : j0 ≤ K)
    (hu0 : K ≤ 4 * u0 + r) :
    ∃ u, u ≡ u0 [MOD 5 ^ (j0 - 1)] ∧ u0 ≤ u ∧ ZeroFreeWord K (2 ^ (4 * u + r) % 10 ^ K) := by
  revert hu0
  induction K, hK using Nat.le_induction with
  | base => exact fun _ => ⟨u0, Nat.ModEq.refl _, le_rfl, hbase⟩
  | succ K hK ih =>
    intro hu0
    obtain ⟨u, hu, hle, hz⟩ := ih (by omega)
    obtain ⟨t, -, ht⟩ := lift_step (by omega) (by omega) hz
    refine ⟨u + t * 5 ^ (K - 1), ?_, by omega, ht⟩
    have hdvd : 5 ^ (j0 - 1) ∣ t * 5 ^ (K - 1) :=
      Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) t
    have : u ≡ u + t * 5 ^ (K - 1) [MOD 5 ^ (j0 - 1)] :=
      (Nat.modEq_iff_dvd' (by omega)).2 (by rw [Nat.add_sub_cancel_left]; exact hdvd)
    exact this.symm.trans hu

/-! ### The starting endings -/

/-- `4 ∣ d`, `r = 3`, `s ≤ 2`: the first `s + 1` digits are those of `2^7 = 128`. -/
lemma base_one {s u0 : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hu : u0 ≡ 1 [MOD 5 ^ s])
    (hlarge : s + 1 ≤ 4 * u0 + 3) : ZeroFreeWord (s + 1) (2 ^ (4 * u0 + 3) % 10 ^ (s + 1)) := by
  rw [two_pow_mod_of_modEq (j := s + 1) (u' := 1) (by omega) (by simpa using hu) hlarge
    (by omega)]
  interval_cases s <;> decide

/-- The ending of width `s ≤ 39` of `2^E`, through the computed ending of width 39. The exponent
is a variable, so the kernel never compares different forms of a huge power. -/
lemma pow_mod_eq_ending_mod {E s : ℕ} (hE : 39 ≤ E) (hlt : E - 39 < 2 ^ 128) (hs : s ≤ 39) :
    2 ^ E % 10 ^ s = ending E 39 % 10 ^ s := by
  rw [ending_eq hE hlt, Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hs)]

/-- The last 38 digits for the center `-1` and `r = 0`, in the exact form used below. -/
theorem check_neg_one_zero_free :
    ∀ i, i < 38 → digit (ending (4 * (5 ^ 38 - 1 + 5 ^ 38) + 0) 39) i ≠ 0 := by decide +kernel

/-- `4 ∤ d`, `r = 0`, `s ≤ 37`: the first `s + 1` digits are those of the zero-free 38-digit
ending of center `-1`. -/
lemma base_neg {s u0 : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 37)
    (hu : u0 ≡ 5 ^ 38 - 1 + 5 ^ 38 [MOD 5 ^ s]) (hlarge : s + 1 ≤ 4 * u0 + 0) :
    ZeroFreeWord (s + 1) (2 ^ (4 * u0 + 0) % 10 ^ (s + 1)) := by
  -- all linear arithmetic first: `omega` must not see the huge power introduced below
  have hs38 : s + 1 ≤ 38 := by omega
  have hs39 : s + 1 ≤ 39 := by omega
  have hs1' : 1 ≤ s + 1 := by omega
  have hu' : u0 ≡ 5 ^ 38 - 1 + 5 ^ 38 [MOD 5 ^ (s + 1 - 1)] := by
    rw [show s + 1 - 1 = s by omega]; exact hu
  have h39 : (39 : ℕ) ≤ 4 * (5 ^ 38 - 1 + 5 ^ 38) + 0 := by norm_num
  have hbig : s + 1 ≤ 4 * (5 ^ 38 - 1 + 5 ^ 38) + 0 := by omega
  have hlt : 4 * (5 ^ 38 - 1 + 5 ^ 38) + 0 - 39 < 2 ^ 128 := by norm_num
  rw [two_pow_mod_of_modEq (j := s + 1) hs1' hu' hlarge hbig, pow_mod_eq_ending_mod h39 hlt hs39]
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
  rw [digit_mod_pow hi]
  exact check_neg_one_zero_free i (Nat.lt_of_lt_of_le hi hs38)

/-! ### The theorem -/

/-- **Theorem 5.1, infinite case.** If `d ≥ 1`, `100 ∤ d` and not (`4 ∤ d` and `5^37 ∣ d`),
then for every `K` the last `K` digits do not force a zero: `K(d) = ∞`. -/
theorem not_forcesZero_of_other {d : ℕ} (hd0 : d ≠ 0) (h100 : ¬ 100 ∣ d)
    (h37 : ¬ (¬ 4 ∣ d ∧ 5 ^ 37 ∣ d)) (K : ℕ) : ¬ ForcesZero d K := by
  -- it suffices to treat large `K`
  suffices H : ∀ K, 39 ≤ K → ¬ ForcesZero d K by
    rintro ⟨a0, h⟩
    exact H (K + 39) (by omega) ⟨a0, fun a ha r hr => by
      obtain ⟨i, hi, hz⟩ := h a ha r hr
      exact ⟨i, by omega, hz⟩⟩
  intro K hK ⟨a0, h⟩
  set t := padicValNat 5 d with htdef
  have hpow : 5 ^ t ∣ d := pow_padicValNat_dvd
  -- a large base `a` with `a^d ≡ u (mod 5^(K-1))` has the same last `K` digits as `2^(4u + r)`
  have finish : ∀ r u, r < 4 → K ≤ 4 * u + r → ZeroFreeWord K (2 ^ (4 * u + r) % 10 ^ K) →
      (∃ b, b ^ d ≡ u [MOD 5 ^ (K - 1)]) → False := by
    intro r u hr hKu hz ⟨b, hb⟩
    set a := b + 5 ^ (K - 1) * (a0 + K) with hadef
    have ha_ge : a0 + K ≤ a := by
      have : 1 ≤ 5 ^ (K - 1) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have hab : a ^ d ≡ u [MOD 5 ^ (K - 1)] := by
      have : a ≡ b [MOD 5 ^ (K - 1)] := by
        unfold Nat.ModEq
        rw [hadef, Nat.add_mul_mod_self_left]
      exact (this.pow d).trans hb
    have hlarge : K ≤ a ^ d := (show K ≤ a by omega).trans (Nat.le_self_pow hd0 a)
    obtain ⟨i, hi, hzi⟩ := h a (by omega) r hr
    rw [← digit_mod_pow hi, two_pow_mod_of_modEq (by omega) hab (by omega) hKu] at hzi
    exact hz.2 i hi hzi
  by_cases h4 : 4 ∣ d
  · -- `4 ∣ d` and `25 ∤ d`: center `1`, `r = 3`
    have ht1 : t ≤ 1 := by
      by_contra ht2
      exact h100 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 25) h4
        ((pow_dvd_pow 5 (show 2 ≤ t by omega)).trans hpow))
    set u0 := 1 + 5 ^ (1 + t) * K with hu0def
    have hu0 : u0 ≡ 1 [MOD 5 ^ (1 + t)] := by
      unfold Nat.ModEq
      rw [hu0def, Nat.add_mul_mod_self_left]
    have hu0K : K ≤ u0 := by
      have : 1 ≤ 5 ^ (1 + t) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    obtain ⟨u, hu, hle, hz⟩ := exists_zero_free_ending (r := 3) (u0 := u0) (j0 := 1 + t + 1) (K := K)
      (by omega)
      (base_one (by omega) (by omega) hu0 (by omega)) (by omega) (by omega)
    rw [show 1 + t + 1 - 1 = 1 + t by omega] at hu
    exact finish 3 u (by norm_num) (by omega) hz (exists_pow_modEq_one hd0 (by omega) (hu.trans hu0))
  · -- `4 ∤ d` and `5^37 ∤ d`: center `-1`, `r = 0`
    have ht36 : t ≤ 36 := by
      by_contra ht
      exact h37 ⟨h4, (pow_dvd_pow 5 (show 37 ≤ t by omega)).trans hpow⟩
    set U := 5 ^ 38 - 1 + 5 ^ 38 with hUdef
    set u0 := U + 5 ^ (1 + t) * K with hu0def
    have hu0 : u0 ≡ U [MOD 5 ^ (1 + t)] := by
      unfold Nat.ModEq
      rw [hu0def, Nat.add_mul_mod_self_left]
    have hu0K : K ≤ u0 := by
      have : 1 ≤ 5 ^ (1 + t) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    obtain ⟨u, hu, hle, hz⟩ := exists_zero_free_ending (r := 0) (u0 := u0) (j0 := 1 + t + 1) (K := K)
      (by omega)
      (base_neg (by omega) (by omega) hu0 (by omega)) (by omega) (by omega)
    rw [show 1 + t + 1 - 1 = 1 + t by omega] at hu
    have hU1 : U + 1 ≡ 0 [MOD 5 ^ (1 + t)] := by
      apply Nat.modEq_zero_iff_dvd.2
      have hU2 : U + 1 = 2 * 5 ^ 38 := by
        have : 1 ≤ 5 ^ 38 := Nat.one_le_pow _ _ (by norm_num)
        rw [hUdef]; omega
      rw [hU2]
      exact Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) 2
    exact finish 0 u (by norm_num) (by omega) hz
      (exists_pow_modEq_neg_one hd0 h4 (by omega) (((hu.trans hu0).add_right 1).trans hU1))

/-- **Theorem 5.1.** For `d ≥ 1`: `K(d) = 13` if `100 ∣ d`; `K(d) = 39` if `4 ∤ d` and
`5^37 ∣ d`; and no fixed number of trailing digits works otherwise. The finite bounds hold for
every `a ≥ 2`. -/
theorem theorem_5_1 {d : ℕ} (hd0 : d ≠ 0) :
    (100 ∣ d → ForcesZero d 13 ∧ ¬ ForcesZero d 12) ∧
    (¬ 4 ∣ d → 5 ^ 37 ∣ d → ForcesZero d 39 ∧ ¬ ForcesZero d 38) ∧
    (¬ 100 ∣ d → ¬ (¬ 4 ∣ d ∧ 5 ^ 37 ∣ d) → ∀ K, ¬ ForcesZero d K) :=
  ⟨fun h => ⟨forcesZero_13 h hd0, not_forcesZero_12 h hd0⟩,
    fun h4 h5 => ⟨forcesZero_39 h4 h5, not_forcesZero_38 h4 h5⟩,
    fun h100 h37 K => not_forcesZero_of_other hd0 h100 h37 K⟩

/-- `100` is the least degree admitting a fixed test. -/
theorem not_forcesZero_of_lt_100 {d : ℕ} (hd0 : d ≠ 0) (hd : d < 100) (K : ℕ) :
    ¬ ForcesZero d K := by
  refine not_forcesZero_of_other hd0 (fun h => ?_) (fun ⟨_, h⟩ => ?_) K
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h; omega
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h
    have : 100 < 5 ^ 37 := by norm_num
    omega

end ZeroFreePowers
