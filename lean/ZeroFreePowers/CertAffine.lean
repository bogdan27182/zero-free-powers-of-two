import ZeroFreePowers.AffineRec
import AffineCompute

/-!
# Certificate 4: affine sums

`F_m(v, α₀, β, t) ≤ 4.602 · 1.6978^m` for all `m`, all `v, α₀`, all `β` prime to 5 and
`0 ≤ t < 1` (`certAffine_of`).

The computation is in `AffineCompute`: for each of `310` balls `β ≡ b (mod 5^(p+1))` a positive
integer witness `W` on `(v mod 2^k, α₀ mod 5^p, t-cell)` passes `checkBall`. This module proves
that a passing witness bounds `F_m` on its ball (`ball_bound`), by induction on `m` through the
one-step recursion `Faff_succ`, and that the balls cover all units up to sign.
-/

namespace ZeroFreePowers

open Finset AffineCompute

/-! ### Node bounds at scale `10^7` -/

lemma rat_abs_eq (q : ℚ) : Rat.abs q = |q| := by
  unfold Rat.abs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (lt_of_not_ge h)).symm

lemma Kbnd_eq (m : ℕ) : AffineCompute.Kbnd m = ZeroFreePowers.Kbnd m := by
  unfold AffineCompute.Kbnd ZeroFreePowers.Kbnd
  rw [rat_abs_eq]
  rfl

lemma Kbnd_nonneg (m : ℕ) : 0 ≤ ZeroFreePowers.Kbnd m := by
  unfold ZeroFreePowers.Kbnd
  have : 0 ≤ nodeE m := by
    unfold nodeE cosE xq piLo
    split_ifs <;> positivity
  positivity

lemma Kt_eq {m : ℕ} (hm : m ≤ 10240) : Kt m = K7 m := by
  unfold Kt K7tab
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  simp [show m < 10241 by omega]

/-- `K(m/10240) ≤ Kt m / 10^7`. -/
theorem Kf_node_le7 {m : ℕ} (hm : m ≤ 10240) : Kf ((m : ℝ) / 10240) ≤ (Kt m : ℝ) / 10 ^ 7 := by
  refine (Kf_node_le_Kbnd hm).trans ?_
  rw [Kt_eq hm, le_div_iff₀ (by norm_num)]
  have h1 : AffineCompute.Kbnd m * 10000000 ≤ ((AffineCompute.Kbnd m * 10000000).ceil : ℚ) :=
    Rat.ceil_le_iff.1 le_rfl
  have hnn : (0 : ℚ) ≤ AffineCompute.Kbnd m * 10000000 := by
    rw [Kbnd_eq]; have := Kbnd_nonneg m; positivity
  have h0 : 0 ≤ (AffineCompute.Kbnd m * 10000000).ceil := by exact_mod_cast hnn.trans h1
  have h2 : ((K7 m : ℕ) : ℤ) = (AffineCompute.Kbnd m * 10000000).ceil := by
    unfold K7; exact Int.toNat_of_nonneg h0
  have h3 : ((AffineCompute.Kbnd m * 10000000 : ℚ) : ℝ) ≤ ((K7 m : ℕ) : ℝ) := by
    rw [show ((K7 m : ℕ) : ℝ) = (((K7 m : ℕ) : ℤ) : ℝ) by norm_cast, h2]
    exact_mod_cast h1
  rw [Kbnd_eq] at h3
  push_cast at h3
  linarith

/-- The chord bound on a cell of width `s/10240`, at scale `10^7`. -/
lemma Kf_cell_le7 {n s : ℕ} (hns : n + s ≤ 10240) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Kf ((n + l * s) / 10240) ≤ (1 - l) * ((Kt n : ℝ) / 10 ^ 7) + l * ((Kt (n + s) : ℝ) / 10 ^ 7) +
      2369 * ((s : ℝ) / 10240) ^ 2 / 8 := by
  have h := abs_kf_chord (a := (n : ℝ) / 10240) (b := ((n + s : ℕ) : ℝ) / 10240) hl0 hl1
  rw [← Kf_eq_kf, ← Kf_eq_kf] at h
  have hu : (1 - l) * ((n : ℝ) / 10240) + l * (((n + s : ℕ) : ℝ) / 10240) = (n + l * s) / 10240 := by
    push_cast; ring
  have hba : ((n + s : ℕ) : ℝ) / 10240 - (n : ℝ) / 10240 = (s : ℝ) / 10240 := by push_cast; ring
  rw [hu, ← Kf_eq_kf, hba] at h
  have h1 := Kf_node_le7 (m := n) (by omega)
  have h2 := Kf_node_le7 (m := n + s) hns
  have hl1' : 0 ≤ 1 - l := by linarith
  calc Kf ((n + l * s) / 10240) ≤ (1 - l) * Kf ((n : ℝ) / 10240) +
        l * Kf (((n + s : ℕ) : ℝ) / 10240) + 2369 * ((s : ℝ) / 10240) ^ 2 / 8 := h
    _ ≤ _ := by gcongr

/-! ### `Nat.all` -/

lemma nat_all_iff {n : ℕ} {f : (i : ℕ) → i < n → Bool} :
    Nat.all n f = true ↔ ∀ i (h : i < n), f i h = true := by
  induction n with
  | zero => simp [Nat.all]
  | succ n ih =>
    rw [Nat.all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-! ### The index lemmas -/

/-- The witness index of `v'` modulo `2^k`: its residue modulo `2^(k-1)` is `ulOf`. -/
lemma vv_index {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15) {v vv : ℤ} {d₀ : ℕ} (hd : d₀ ≤ 9)
    (h2 : (2 : ℤ) ∣ v - d₀) (h : 10 * vv ≡ v - d₀ [ZMOD 2 ^ k]) :
    ((vv % 2 ^ k).toNat = ulOf k (v % 2 ^ k).toNat d₀ ∨
      (vv % 2 ^ k).toNat = ulOf k (v % 2 ^ k).toNat d₀ + 2 ^ (k - 1)) := by
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  set u := (v % 2 ^ k).toNat with hu
  set x := (vv % 2 ^ k).toNat with hx
  have hu' : (u : ℤ) = v % 2 ^ k := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hx' : (x : ℤ) = vv % 2 ^ k := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hxlt : x < 2 ^ k := by
    have : (x : ℤ) < 2 ^ k := hx' ▸ Int.emod_lt_of_pos vv hpos
    exact_mod_cast this
  have h32 : 32 ≤ 2 ^ (k + 4) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- parity of `u`
  have hu2 : (u + d₀) % 2 = 0 := by
    have hk2 : (2 : ℤ) ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have e1 : (u : ℤ) % 2 = v % 2 := by rw [hu', Int.emod_emod_of_dvd _ hk2]
    omega
  set Z := (u + 2 ^ (k + 4) - d₀) / 2 with hZ
  have hZ2 : 2 * Z = u + 2 ^ (k + 4) - d₀ := by
    have : (2 ^ (k + 4)) % 2 = 0 := by rw [pow_succ]; omega
    omega
  -- `10 x ≡ 2 Z (mod 2^k)` in `ℕ`
  have hZ2z : (2 : ℤ) * Z = (u : ℤ) + 2 ^ (k + 4) - d₀ := by
    have : ((2 * Z : ℕ) : ℤ) = ((u + 2 ^ (k + 4) - d₀ : ℕ) : ℤ) := by rw [hZ2]
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  have hmod : 10 * x ≡ 2 * Z [MOD 2 ^ k] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [hZ2z]
    have e1 : (x : ℤ) ≡ vv [ZMOD 2 ^ k] := by rw [hx']; exact Int.mod_modEq _ _
    have e2 : (u : ℤ) ≡ v [ZMOD 2 ^ k] := by rw [hu']; exact Int.mod_modEq _ _
    have e3 : ((2 : ℤ) ^ (k + 4)) ≡ 0 [ZMOD 2 ^ k] :=
      Int.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (by omega))
    calc 10 * (x : ℤ) ≡ 10 * vv [ZMOD 2 ^ k] := e1.mul_left 10
      _ ≡ v - d₀ [ZMOD 2 ^ k] := h
      _ ≡ u - d₀ [ZMOD 2 ^ k] := e2.symm.sub_right _
      _ = u + 0 - d₀ := by ring
      _ ≡ u + 2 ^ (k + 4) - d₀ [ZMOD 2 ^ k] := ((Int.ModEq.refl _).add e3.symm).sub_right _
  -- `5 x ≡ Z (mod 2^(k-1))`, then `x ≡ 3277 Z`
  have hk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hk, show 10 * x = 2 * (5 * x) by ring] at hmod
  have h5 := Nat.ModEq.mul_left_cancel' (by norm_num) hmod
  have h3277 : x ≡ 3277 * Z [MOD 2 ^ (k - 1)] := by
    have e1 : 16385 * x ≡ x [MOD 2 ^ (k - 1)] := by
      have : 16385 * x = x + 2 ^ (k - 1) * (2 ^ (14 - (k - 1)) * x) := by
        rw [← mul_assoc, ← pow_add, show k - 1 + (14 - (k - 1)) = 14 by omega]; ring
      rw [this]; unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
    calc x ≡ 16385 * x [MOD 2 ^ (k - 1)] := e1.symm
      _ = 3277 * (5 * x) := by ring
      _ ≡ 3277 * Z [MOD 2 ^ (k - 1)] := h5.mul_left _
  have hul : x % 2 ^ (k - 1) = ulOf k u d₀ := by
    unfold ulOf
    rw [← hZ, mul_comm Z 3277]
    exact h3277
  -- `x = ul` or `x = ul + 2^(k-1)`
  have hd := Nat.div_add_mod x (2 ^ (k - 1))
  have hq : x / 2 ^ (k - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [hk] at hxlt; linarith
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h0 | h1
  · left
    rw [Nat.lt_one_iff.1 h0, mul_zero, zero_add, hul] at hd
    exact hd.symm
  · right
    rw [h1, mul_one, hul] at hd
    rw [← hd]; ring

lemma five_pow_odd (p : ℕ) : 5 ^ p % 2 = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ]; omega

/-- The witness index of `α'` modulo `5^p` is `qOf`. -/
lemma aa_index {p : ℕ} (hp : 1 ≤ p) {α β aa : ℤ} {b d₀ h₀ : ℕ} (hh : h₀ ≤ 9)
    (hβ : β ≡ b [ZMOD 5 ^ (p + 1)]) (h : 10 * aa ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (p + 1)]) :
    (aa % 5 ^ p).toNat = qOf b p (α % 5 ^ p).toNat ((α % 5 ^ (p + 1)) / 5 ^ p).toNat d₀ h₀ := by
  set S := 5 ^ p with hS
  set M := 5 ^ (p + 1) with hM
  have hMS : M = 5 * S := by rw [hM, hS, pow_succ]; ring
  have hSpos : (0 : ℤ) < S := by positivity
  have hMpos : (0 : ℤ) < M := by positivity
  have hM25 : 25 ≤ M := by
    rw [hM]; calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set a := (α % S).toNat with ha
  set atop := ((α % M) / S).toNat with hatop
  have ha' : (a : ℤ) = α % S := Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have hatop' : (atop : ℤ) = (α % M) / S :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (Int.emod_nonneg _ hMpos.ne') hSpos.le)
  have hSM : (S : ℤ) ∣ M := ⟨5, by push_cast [hMS]; ring⟩
  -- `a + atop S = α mod M`
  have hsplit : (a : ℤ) + atop * S = α % M := by
    rw [ha', hatop', ← Int.emod_emod_of_dvd α hSM]
    have := Int.mul_ediv_add_emod (α % M) S
    linarith
  set X := (a + atop * S + (M - 1) * (b % M) * d₀ + (M - h₀)) % M with hX
  -- `X ≡ α - β d₀ - h₀ (mod M)` and `10 z ≡ X` with `z = aa mod M`
  set z := (aa % M).toNat with hz
  have hz' : (z : ℤ) = aa % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hMpos.ne')
  have hXmod : 10 * z ≡ X [MOD M] := by
    rw [← Int.natCast_modEq_iff, hX]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : h₀ ≤ M)]
    push_cast
    have e1 : (z : ℤ) ≡ aa [ZMOD M] := by rw [hz']; exact Int.mod_modEq _ _
    have e2 : ((b % M : ℕ) : ℤ) ≡ β [ZMOD M] := by
      push_cast; exact (Int.mod_modEq _ _).trans hβ.symm
    have e3 : (a : ℤ) + atop * S ≡ α [ZMOD M] := by rw [hsplit]; exact Int.mod_modEq _ _
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    calc 10 * (z : ℤ) ≡ 10 * aa [ZMOD M] := e1.mul_left 10
      _ ≡ α - β * d₀ - h₀ [ZMOD M] := h
      _ ≡ (a + atop * S) + (M - 1) * β * d₀ + (M - h₀) [ZMOD M] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨c, hc⟩ := Int.ModEq.dvd e3
          exact ⟨β * d₀ + 1 - c, by linear_combination (-1 : ℤ) * hc⟩
      _ ≡ (a + atop * S) + (M - 1) * ((b % M : ℕ) : ℤ) * d₀ + (M - h₀) [ZMOD M] := by
          exact ((Int.ModEq.refl _).add (((e2.symm).mul_left _).mul_right _)).add (Int.ModEq.refl _)
  -- `5 ∣ X`
  have h5X : 5 ∣ X := by
    have := hXmod.of_dvd (show 5 ∣ M by rw [hMS]; exact dvd_mul_right 5 S)
    unfold Nat.ModEq at this
    omega
  obtain ⟨Y, hY⟩ := h5X
  rw [hY, hMS, show 10 * z = 5 * (2 * z) by ring] at hXmod
  have h2z := Nat.ModEq.mul_left_cancel' (by norm_num) hXmod
  -- multiply by `inv2 = (S+1)/2`
  have hinv : 2 * inv2 p = S + 1 := by
    unfold inv2; have := five_pow_odd p; rw [← hS] at this; omega
  have hz2 : z ≡ Y * inv2 p [MOD S] := by
    have e1 : z * (S + 1) ≡ z [MOD S] := by
      unfold Nat.ModEq; rw [mul_add, mul_one, Nat.add_comm, Nat.add_mul_mod_self_right]
    calc z ≡ z * (S + 1) [MOD S] := e1.symm
      _ = 2 * z * inv2 p := by rw [← hinv]; ring
      _ ≡ Y * inv2 p [MOD S] := h2z.mul_right _
  -- conclude
  have hzS : (aa % S).toNat = z % S := by
    have e : (aa % S) = ((z : ℤ) % S) := by
      rw [hz', Int.emod_emod_of_dvd aa hSM]
    rw [e]
    have : ((z % S : ℕ) : ℤ) = (z : ℤ) % S := by push_cast; rfl
    rw [← this, Int.toNat_natCast]
  rw [show ((5 : ℤ) ^ p) = (S : ℤ) by rw [hS]; push_cast; rfl,
    show ((5 : ℤ) ^ (p + 1)) = (M : ℤ) by rw [hM]; push_cast; rfl, hzS]
  unfold qOf
  rw [← hS, ← hM, ← hX, hY, Nat.mul_div_cancel_left Y (by norm_num)]
  exact hz2

/-- The cell of `(h₀ + t)/10`. -/
lemma floor_cell_N {N h₀ : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t) :
    ⌊(N : ℝ) * ((h₀ + t) / 10)⌋₊ = (h₀ * N + ⌊(N : ℝ) * t⌋₊) / 10 := by
  set i := ⌊(N : ℝ) * t⌋₊ with hi
  have hi1 : (i : ℝ) ≤ N * t := Nat.floor_le (by positivity)
  have hi2 : (N : ℝ) * t < i + 1 := Nat.lt_floor_add_one _
  rw [Nat.floor_eq_iff (by positivity)]
  set n := (h₀ * N + i) / 10 with hn
  have h1 : 10 * n ≤ h₀ * N + i := Nat.mul_div_le _ _
  have h2 : h₀ * N + i < 10 * (n + 1) := by
    have := Nat.lt_mul_div_succ (h₀ * N + i) (by norm_num : 0 < 10); rw [hn]; linarith
  have h1' : (10 * n : ℝ) ≤ h₀ * N + i := by exact_mod_cast h1
  have h2' : (h₀ * N + i + 1 : ℝ) ≤ 10 * (n + 1) := by exact_mod_cast h2
  constructor
  · rw [show (N : ℝ) * ((h₀ + t) / 10) = (h₀ * N + N * t) / 10 by ring, le_div_iff₀ (by norm_num)]
    linarith
  · rw [show (N : ℝ) * ((h₀ + t) / 10) = (h₀ * N + N * t) / 10 by ring, div_lt_iff₀ (by norm_num)]
    linarith

/-! ### The one-step inequality -/

/-- The witness as a function of `(v, α₀, t)`. -/
noncomputable def Gval (B : Ball) (W : Array ℕ) (v α : ℤ) (t : ℝ) : ℝ :=
  (W.getD (wIdx B (v % 2 ^ B.k).toNat (α % 5 ^ B.p).toNat ⌊(B.N : ℝ) * t⌋₊) 0 : ℝ)

/-- The admissible balls. -/
structure BallOK (B : Ball) : Prop where
  k1 : 1 ≤ B.k
  k15 : B.k ≤ 15
  p1 : 1 ≤ B.p
  N0 : 0 < B.N
  gN : 1024 / B.N * B.N = 1024

lemma pad7_spec {N : ℕ} (hN : 0 < N) : 2369 * 10000000 ≤ pad7 N * (8 * (10 * N) ^ 2) := by
  unfold pad7
  set D := 8 * (10 * N) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have h1 := Nat.div_add_mod (2369 * 10000000 + D - 1) D
  have h2 := Nat.mod_lt (2369 * 10000000 + D - 1) hD0
  rw [mul_comm] at h1
  have h3 : (2369 * 10000000 + D - 1) / D * D + (2369 * 10000000 + D - 1) % D =
      2369 * 10000000 + D - 1 := h1
  omega

lemma pad_le {N : ℕ} (hgN : 1024 / N * N = 1024) (hN : 0 < N) :
    2369 * (((1024 / N : ℕ) : ℝ) / 10240) ^ 2 / 8 ≤ (pad7 N : ℝ) / 10 ^ 7 := by
  have hg : ((1024 / N : ℕ) : ℝ) / 10240 = 1 / (10 * N) := by
    have : ((1024 / N : ℕ) : ℝ) * N = 1024 := by exact_mod_cast hgN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    linarith
  rw [hg]
  have hs := pad7_spec hN
  have hs' : (2369 * 10000000 : ℝ) ≤ (pad7 N : ℝ) * (8 * (10 * N) ^ 2) := by exact_mod_cast hs
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  rw [div_pow, one_pow]
  have hpos : (0 : ℝ) < (10 * N) ^ 2 := by positivity
  rw [show 2369 * (1 / (10 * (N : ℝ)) ^ 2) * 10 ^ 7 = 2369 * 10000000 / (10 * N) ^ 2 by ring,
    div_le_iff₀ hpos]
  nlinarith

/-- The `Gval` of a successor point is at most the corresponding `Umax`. -/
lemma Gval_le_Umax {B : Ball} (hB : BallOK B) (W : Array ℕ) {v α β vv aa : ℤ} {d₀ h₀ : ℕ}
    (hd : d₀ ≤ 9) (hh : h₀ ≤ 9) (hβ : β ≡ B.b [ZMOD 5 ^ (B.p + 1)])
    (h2 : (2 : ℤ) ∣ v - d₀) (hvv : 10 * vv ≡ v - d₀ [ZMOD 2 ^ B.k])
    (haa : 10 * aa ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (B.p + 1)]) {t : ℝ} (ht0 : 0 ≤ t) :
    Gval B W vv aa ((h₀ + t) / 10) ≤
      (Umax B W (ulOf B.k (v % 2 ^ B.k).toNat d₀)
        (qOf B.b B.p (α % 5 ^ B.p).toNat ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat d₀ h₀)
        ((h₀ * B.N + ⌊(B.N : ℝ) * t⌋₊) / 10) : ℝ) := by
  unfold Gval
  rw [floor_cell_N hB.N0 ht0, aa_index hB.p1 hh hβ haa]
  unfold Umax
  rcases vv_index hB.k1 hB.k15 hd h2 hvv with h | h <;> rw [h] <;> push_cast <;>
    simp only [le_max_left, le_max_right]

/-- The three contributions of one digit to a row. -/
def rowSL (B : Ball) (W : Array ℕ) (i : ℕ) (dd : DigitData) : ℕ :=
  Kt (1024 / B.N * (dd.c0 * B.N + i)) * Umax B W dd.ul dd.q0 ((dd.c0 * B.N + i) / 10) +
    Kt (1024 / B.N * ((dd.c0 + 5) * B.N + i)) * Umax B W dd.ul dd.q1 (((dd.c0 + 5) * B.N + i) / 10)

def rowSR (B : Ball) (W : Array ℕ) (i : ℕ) (dd : DigitData) : ℕ :=
  Kt (1024 / B.N * (dd.c0 * B.N + i) + 1024 / B.N) * Umax B W dd.ul dd.q0 ((dd.c0 * B.N + i) / 10) +
    Kt (1024 / B.N * ((dd.c0 + 5) * B.N + i) + 1024 / B.N) *
      Umax B W dd.ul dd.q1 (((dd.c0 + 5) * B.N + i) / 10)

def rowSW (B : Ball) (W : Array ℕ) (i : ℕ) (dd : DigitData) : ℕ :=
  Umax B W dd.ul dd.q0 ((dd.c0 * B.N + i) / 10) + Umax B W dd.ul dd.q1 (((dd.c0 + 5) * B.N + i) / 10)

lemma rowStep_eq (B : Ball) (W : Array ℕ) (i : ℕ) (acc : RowAcc) (dd : DigitData) :
    rowStep B W i acc dd =
      ⟨acc.sL + rowSL B W i dd, acc.sR + rowSR B W i dd, acc.sW + rowSW B W i dd⟩ := by
  unfold rowStep rowSL rowSR rowSW
  simp only [RowAcc.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- **One digit `d₀`.** -/
lemma digit_bound {B : Ball} (hB : BallOK B) (W : Array ℕ) {v α β vv : ℤ} {aa : ℕ → ℤ} {d₀ : ℕ}
    (hd : d₀ ≤ 9) (hβ : β ≡ B.b [ZMOD 5 ^ (B.p + 1)]) (h2 : (2 : ℤ) ∣ v - d₀)
    (hvv : 10 * vv ≡ v - d₀ [ZMOD 2 ^ B.k])
    (haa : ∀ h₀ : ℕ, (5 : ℤ) ∣ α - β * d₀ - h₀ → 10 * aa h₀ ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (B.p + 1)])
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ h₀ ∈ range 10, (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
      Kf ((h₀ + t) / 10) / 10 * Gval B W vv (aa h₀) ((h₀ + t) / 10) else 0) ≤
    ((1 - ((B.N : ℝ) * t - ⌊(B.N : ℝ) * t⌋₊)) *
        rowSL B W ⌊(B.N : ℝ) * t⌋₊ (digitData B (v % 2 ^ B.k).toNat (α % 5 ^ B.p).toNat
          ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat d₀) +
      ((B.N : ℝ) * t - ⌊(B.N : ℝ) * t⌋₊) *
        rowSR B W ⌊(B.N : ℝ) * t⌋₊ (digitData B (v % 2 ^ B.k).toNat (α % 5 ^ B.p).toNat
          ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat d₀) +
      pad7 B.N * rowSW B W ⌊(B.N : ℝ) * t⌋₊ (digitData B (v % 2 ^ B.k).toNat (α % 5 ^ B.p).toNat
          ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat d₀)) / 10 ^ 8 := by
  set u := (v % 2 ^ B.k).toNat with hu
  set a := (α % 5 ^ B.p).toNat with ha
  set atop := ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat with hatop
  set i := ⌊(B.N : ℝ) * t⌋₊ with hi
  set N := B.N with hNdef
  have hN := hB.N0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hi1 : (i : ℝ) ≤ N * t := Nat.floor_le (by positivity)
  have hi2 : (N : ℝ) * t < i + 1 := Nat.lt_floor_add_one _
  have hiN : i < N := by
    have : (i : ℝ) < N := by nlinarith
    exact_mod_cast this
  set l := (N : ℝ) * t - i with hl
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  set g := 1024 / N with hg
  have hgN : g * N = 1024 := hB.gN
  set c0 := c0Of B.b a d₀ with hc0
  have hc05 : c0 < 5 := Nat.mod_lt _ (by norm_num)
  -- the two frequency digits
  have hS5 : (0 : ℤ) < 5 ^ B.p := by positivity
  have hαa : (5 : ℤ) ∣ α - a := by
    have ha' : (a : ℤ) = α % 5 ^ B.p := Int.toNat_of_nonneg (Int.emod_nonneg _ hS5.ne')
    rw [ha']
    have e : α - α % 5 ^ B.p = 5 ^ B.p * (α / 5 ^ B.p) := by
      have := Int.mul_ediv_add_emod α (5 ^ B.p); linarith
    rw [e]
    exact Dvd.dvd.mul_right (dvd_pow_self 5 (by have := hB.p1; omega)) _
  have hβb : (5 : ℤ) ∣ β * d₀ - (B.b * d₀ : ℕ) := by
    have := (dvd_pow_self 5 (by omega : B.p + 1 ≠ 0)).trans (Int.ModEq.dvd hβ.symm)
    push_cast
    rw [show β * d₀ - B.b * d₀ = (β - B.b) * d₀ by ring]
    exact Dvd.dvd.mul_right this _
  have hfilt : (range 10).filter (fun h₀ : ℕ => (5 : ℤ) ∣ α - β * d₀ - h₀) = {c0, c0 + 5} := by
    ext h₀
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    generalize β * d₀ = Y at hβb ⊢
    have hc0' : c0 = (a + 4 * (B.b * d₀)) % 5 := by rw [hc0, c0Of]; ring_nf
    generalize B.b * d₀ = Yb at hβb hc0'
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair (by omega)]
  -- each term
  have hterm : ∀ h₀ : ℕ, h₀ ≤ 9 → (5 : ℤ) ∣ α - β * d₀ - h₀ → h₀ = c0 ∨ h₀ = c0 + 5 →
      Kf ((h₀ + t) / 10) / 10 * Gval B W vv (aa h₀) ((h₀ + t) / 10) ≤
        ((1 - l) * ((Kt (g * (h₀ * N + i)) : ℝ) / 10 ^ 7) +
          l * ((Kt (g * (h₀ * N + i) + g) : ℝ) / 10 ^ 7) + (pad7 N : ℝ) / 10 ^ 7) / 10 *
        (Umax B W (ulOf B.k u d₀) (qOf B.b B.p a atop d₀ h₀) ((h₀ * N + i) / 10) : ℝ) := by
    intro h₀ hh h5 _
    have hG := Gval_le_Umax hB W hd hh hβ h2 hvv (haa h₀ h5) ht0
    rw [← hu, ← ha, ← hatop, ← hi] at hG
    have hu' : ((h₀ : ℝ) + t) / 10 = ((g * (h₀ * N + i) : ℕ) + l * (g : ℕ)) / 10240 := by
      have : (g : ℝ) * N = 1024 := by exact_mod_cast hgN
      rw [hl]; push_cast
      field_simp
      nlinarith
    have hK := Kf_cell_le7 (n := g * (h₀ * N + i)) (s := g) (by
      calc g * (h₀ * N + i) + g = g * (h₀ * N + i + 1) := by ring
        _ ≤ g * (h₀ * N + N) := Nat.mul_le_mul_left _ (by omega)
        _ = 1024 * (h₀ + 1) := by rw [← hgN]; ring
        _ ≤ 10240 := by omega) hl0 hl1
    rw [← hu'] at hK
    have hpad := pad_le hB.gN hN
    rw [← hg] at hpad
    have hKf0 := Kf_nonneg ((h₀ + t) / 10)
    have hG0 : 0 ≤ Gval B W vv (aa h₀) ((h₀ + t) / 10) := by unfold Gval; positivity
    calc Kf ((h₀ + t) / 10) / 10 * Gval B W vv (aa h₀) ((h₀ + t) / 10)
        ≤ Kf ((h₀ + t) / 10) / 10 *
          (Umax B W (ulOf B.k u d₀) (qOf B.b B.p a atop d₀ h₀) ((h₀ * N + i) / 10) : ℝ) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          linarith
  have hc5 : (5 : ℤ) ∣ α - β * d₀ - c0 := by
    have := (Finset.ext_iff.1 hfilt c0).2 (by simp)
    exact (Finset.mem_filter.1 this).2
  have hc55 : (5 : ℤ) ∣ α - β * d₀ - ((c0 + 5 : ℕ) : ℤ) := by
    have := (Finset.ext_iff.1 hfilt (c0 + 5)).2 (by simp)
    exact (Finset.mem_filter.1 this).2
  have t1 := hterm c0 (by omega) hc5 (Or.inl rfl)
  have t2 := hterm (c0 + 5) (by omega) hc55 (Or.inr rfl)
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  unfold rowSL rowSR rowSW digitData
  simp only
  rw [← hc0, ← hg, ← hNdef]
  push_cast
  ring

/-! ### One row of the check -/

lemma sum_parity_even {v : ℤ} (hv : v % 2 = 0) (f : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d then f d else 0) = f 2 + f 4 + f 6 + f 8 := by
  rw [sum_Icc_one_nine]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  ring

lemma sum_parity_odd {v : ℤ} (hv : v % 2 = 1) (f : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d then f d else 0) =
      f 1 + f 3 + f 5 + f 7 + f 9 := by
  rw [sum_Icc_one_nine]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  ring

/-- The row inequality extracted from `checkBall`. -/
lemma row_of_check {B : Ball} (W : Array ℕ) (hW : checkBall B W = true) {u a atop i : ℕ}
    (hu : u < 2 ^ B.k) (ha : a < 5 ^ B.p) (hatop : atop < 5) (hi : i < B.N) :
    rowVal B W ((digitList u).map (digitData B u a atop)) i ≤
      169780000 * W.getD (wIdx B u a i) 0 := by
  unfold checkBall at hW
  rw [Bool.and_eq_true, List.all_eq_true] at hW
  have h1 := hW.2 _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)
  change checkU B W u = true at h1
  unfold checkU at h1
  rw [nat_all_iff] at h1
  have h2 := h1 a ha
  rw [nat_all_iff] at h2
  have h3 := h2 atop hatop
  simp only at h3
  rw [nat_all_iff] at h3
  have h4 := h3 i hi
  exact of_decide_eq_true h4

lemma bounds_of_check {B : Ball} (W : Array ℕ) (hW : checkBall B W = true) {j : ℕ}
    (hj : j < 2 ^ B.k * 5 ^ B.p * B.N) :
    10000000000 ≤ 4602 * W.getD j 0 ∧ W.getD j 0 ≤ 10000000 := by
  unfold checkBall at hW
  rw [Bool.and_eq_true, nat_all_iff] at hW
  have := hW.1 j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

lemma wIdx_lt {B : Ball} {u a i : ℕ} (hu : u < 2 ^ B.k) (ha : a < 5 ^ B.p) (hi : i < B.N) :
    wIdx B u a i < 2 ^ B.k * 5 ^ B.p * B.N := by
  unfold wIdx
  have h1 : u * 5 ^ B.p + a < 2 ^ B.k * 5 ^ B.p := by
    calc u * 5 ^ B.p + a < u * 5 ^ B.p + 5 ^ B.p := by omega
      _ = (u + 1) * 5 ^ B.p := by ring
      _ ≤ 2 ^ B.k * 5 ^ B.p := Nat.mul_le_mul_right _ hu
  calc (u * 5 ^ B.p + a) * B.N + i < (u * 5 ^ B.p + a) * B.N + B.N := by omega
    _ = (u * 5 ^ B.p + a + 1) * B.N := by ring
    _ ≤ 2 ^ B.k * 5 ^ B.p * B.N := Nat.mul_le_mul_right _ h1

/-- **The one-step inequality.** -/
theorem one_step {B : Ball} (hB : BallOK B) (W : Array ℕ) (hW : checkBall B W = true)
    {v α β : ℤ} (hβ : β ≡ B.b [ZMOD 5 ^ (B.p + 1)]) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (vv : ℕ → ℤ) (aa : ℕ → ℕ → ℤ)
    (hvv : ∀ d₀ : ℕ, (2 : ℤ) ∣ v - d₀ → 10 * vv d₀ ≡ v - d₀ [ZMOD 2 ^ B.k])
    (haa : ∀ d₀ h₀ : ℕ, (5 : ℤ) ∣ α - β * d₀ - h₀ →
      10 * aa d₀ h₀ ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (B.p + 1)]) :
    ∑ d₀ ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d₀ then ∑ h₀ ∈ range 10,
      (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
        Kf ((h₀ + t) / 10) / 10 * Gval B W (vv d₀) (aa d₀ h₀) ((h₀ + t) / 10) else 0) else 0) ≤
    ηc * Gval B W v α t := by
  set u := (v % 2 ^ B.k).toNat with hu
  set a := (α % 5 ^ B.p).toNat with ha
  set atop := ((α % 5 ^ (B.p + 1)) / 5 ^ B.p).toNat with hatop
  set i := ⌊(B.N : ℝ) * t⌋₊ with hi
  set l := (B.N : ℝ) * t - i with hl
  have hNr : (0 : ℝ) < B.N := by exact_mod_cast hB.N0
  have hi1 : (i : ℝ) ≤ B.N * t := Nat.floor_le (by positivity)
  have hi2 : (B.N : ℝ) * t < i + 1 := Nat.lt_floor_add_one _
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hiN : i < B.N := by
    have : (i : ℝ) < B.N := by nlinarith
    exact_mod_cast this
  have h2k : (0 : ℤ) < 2 ^ B.k := by positivity
  have h5p : (0 : ℤ) < 5 ^ B.p := by positivity
  have h5p1 : (0 : ℤ) < 5 ^ (B.p + 1) := by positivity
  have hu_lt : u < 2 ^ B.k := by
    have : v % 2 ^ B.k < 2 ^ B.k := Int.emod_lt_of_pos v h2k
    have h0 : 0 ≤ v % 2 ^ B.k := Int.emod_nonneg v h2k.ne'
    have : ((u : ℕ) : ℤ) < 2 ^ B.k := by rw [hu, Int.toNat_of_nonneg h0]; exact this
    exact_mod_cast this
  have ha_lt : a < 5 ^ B.p := by
    have : α % 5 ^ B.p < 5 ^ B.p := Int.emod_lt_of_pos α h5p
    have h0 : 0 ≤ α % 5 ^ B.p := Int.emod_nonneg α h5p.ne'
    have : ((a : ℕ) : ℤ) < 5 ^ B.p := by rw [ha, Int.toNat_of_nonneg h0]; exact this
    exact_mod_cast this
  have hatop_lt : atop < 5 := by
    have h0 : 0 ≤ α % 5 ^ (B.p + 1) := Int.emod_nonneg α h5p1.ne'
    have h1 : α % 5 ^ (B.p + 1) < 5 ^ (B.p + 1) := Int.emod_lt_of_pos α h5p1
    have h2 : α % 5 ^ (B.p + 1) / 5 ^ B.p < 5 := by
      rw [Int.ediv_lt_iff_lt_mul h5p]; exact lt_of_lt_of_eq h1 (by ring)
    have h3 : 0 ≤ α % 5 ^ (B.p + 1) / 5 ^ B.p := Int.ediv_nonneg h0 h5p.le
    have : ((atop : ℕ) : ℤ) < 5 := by rw [hatop, Int.toNat_of_nonneg h3]; exact h2
    exact_mod_cast this
  have hrow := row_of_check W hW hu_lt ha_lt hatop_lt hiN
  have hG : Gval B W v α t = (W.getD (wIdx B u a i) 0 : ℝ) := rfl
  set Wv := W.getD (wIdx B u a i) 0 with hWv
  -- each digit
  have hdig : ∀ d₀ : ℕ, d₀ ≤ 9 → (2 : ℤ) ∣ v - d₀ →
      ∑ h₀ ∈ range 10, (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
        Kf ((h₀ + t) / 10) / 10 * Gval B W (vv d₀) (aa d₀ h₀) ((h₀ + t) / 10) else 0) ≤
      ((1 - l) * rowSL B W i (digitData B u a atop d₀) + l * rowSR B W i (digitData B u a atop d₀) +
        pad7 B.N * rowSW B W i (digitData B u a atop d₀)) / 10 ^ 8 :=
    fun d₀ hd h2 => digit_bound hB W hd hβ h2 (hvv d₀ h2) (haa d₀) ht0 ht1
  have hpar : v % 2 = (u : ℤ) % 2 := by
    have h0 : 0 ≤ v % 2 ^ B.k := Int.emod_nonneg v h2k.ne'
    rw [hu, Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_pow_self 2 (by have := hB.k1; omega))]
  have hfin : ∀ SL SR SW : ℕ, max SL SR + pad7 B.N * SW ≤ 169780000 * Wv →
      ((1 - l) * SL + l * SR + pad7 B.N * SW) / 10 ^ 8 ≤ ηc * Wv := by
    intro SL SR SW h
    have h' : ((max SL SR : ℕ) : ℝ) + pad7 B.N * SW ≤ 169780000 * Wv := by exact_mod_cast h
    have e1 : (SL : ℝ) ≤ ((max SL SR : ℕ) : ℝ) := by exact_mod_cast le_max_left SL SR
    have e2 : (SR : ℝ) ≤ ((max SL SR : ℕ) : ℝ) := by exact_mod_cast le_max_right SL SR
    have : (1 - l) * SL + l * SR ≤ ((max SL SR : ℕ) : ℝ) := by nlinarith
    unfold ηc
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  rw [hG]
  rcases Int.emod_two_eq_zero_or_one v with hv | hv
  · -- `v` even: digits 2, 4, 6, 8
    have hu2 : u % 2 = 0 := by have := hpar; omega
    rw [sum_parity_even hv]
    have hds : (digitList u).map (digitData B u a atop) =
        [digitData B u a atop 2, digitData B u a atop 4, digitData B u a atop 6,
          digitData B u a atop 8] := by simp [digitList, hu2]
    rw [hds] at hrow
    unfold rowVal at hrow
    simp only [List.foldl, rowStep_eq, zero_add] at hrow
    have := hfin _ _ _ hrow
    have e2 := hdig 2 (by norm_num) (by push_cast; omega)
    have e4 := hdig 4 (by norm_num) (by push_cast; omega)
    have e6 := hdig 6 (by norm_num) (by push_cast; omega)
    have e8 := hdig 8 (by norm_num) (by push_cast; omega)
    push_cast at this
    linarith
  · -- `v` odd: digits 1, 3, 5, 7, 9
    have hu2 : u % 2 = 1 := by have := hpar; omega
    rw [sum_parity_odd hv]
    have hds : (digitList u).map (digitData B u a atop) =
        [digitData B u a atop 1, digitData B u a atop 3, digitData B u a atop 5,
          digitData B u a atop 7, digitData B u a atop 9] := by simp [digitList, hu2]
    rw [hds] at hrow
    unfold rowVal at hrow
    simp only [List.foldl, rowStep_eq, zero_add] at hrow
    have := hfin _ _ _ hrow
    have e1 := hdig 1 (by norm_num) (by push_cast; omega)
    have e3 := hdig 3 (by norm_num) (by push_cast; omega)
    have e5 := hdig 5 (by norm_num) (by push_cast; omega)
    have e7 := hdig 7 (by norm_num) (by push_cast; omega)
    have e9 := hdig 9 (by norm_num) (by push_cast; omega)
    push_cast at this
    linarith

/-! ### Induction on `m` -/

lemma exists_aa (M : ℕ) (α β : ℤ) : ∃ aa : ℕ → ℕ → ℤ, ∀ d h : ℕ, (5 : ℤ) ∣ α - β * d - h →
    10 * aa d h ≡ α - β * d - h [ZMOD 5 ^ (M + 1)] := by
  have hc : IsCoprime (2 : ℤ) (5 ^ M) :=
    IsCoprime.pow_right (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  obtain ⟨x, y, hxy⟩ := hc
  refine ⟨fun d h => (α - β * d - h) / 5 * x, fun d h h5 => ?_⟩
  obtain ⟨E, hE⟩ := h5
  simp only [hE, Int.mul_ediv_cancel_left E (by norm_num : (5 : ℤ) ≠ 0)]
  rw [Int.modEq_iff_dvd]
  refine ⟨E * y, ?_⟩
  rw [pow_succ]
  linear_combination (-5 * E) * hxy

lemma Gval_bounds {B : Ball} (hB : BallOK B) (W : Array ℕ) (hW : checkBall B W = true)
    (v α : ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    10000000000 ≤ 4602 * Gval B W v α t ∧ Gval B W v α t ≤ 10000000 := by
  have h2k : (0 : ℤ) < 2 ^ B.k := by positivity
  have h5p : (0 : ℤ) < 5 ^ B.p := by positivity
  have hu : (v % 2 ^ B.k).toNat < 2 ^ B.k := by
    have h1 := Int.emod_lt_of_pos v h2k
    have h0 := Int.emod_nonneg v h2k.ne'
    have : (((v % 2 ^ B.k).toNat : ℕ) : ℤ) < 2 ^ B.k := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  have ha : (α % 5 ^ B.p).toNat < 5 ^ B.p := by
    have h1 := Int.emod_lt_of_pos α h5p
    have h0 := Int.emod_nonneg α h5p.ne'
    have : (((α % 5 ^ B.p).toNat : ℕ) : ℤ) < 5 ^ B.p := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  have hi : ⌊(B.N : ℝ) * t⌋₊ < B.N := by
    have hNr : (0 : ℝ) < B.N := by exact_mod_cast hB.N0
    have h1 : (⌊(B.N : ℝ) * t⌋₊ : ℝ) ≤ B.N * t := Nat.floor_le (by positivity)
    have : (⌊(B.N : ℝ) * t⌋₊ : ℝ) < B.N := by nlinarith
    exact_mod_cast this
  have := bounds_of_check W hW (wIdx_lt hu ha hi)
  unfold Gval
  constructor
  · exact_mod_cast this.1
  · exact_mod_cast this.2

/-- **The bound on one ball.** -/
theorem ball_bound {B : Ball} (hB : BallOK B) (W : Array ℕ) (hW : checkBall B W = true) :
    ∀ (m : ℕ) (v α β : ℤ) (t : ℝ), β ≡ B.b [ZMOD 5 ^ (B.p + 1)] → 0 ≤ t → t < 1 →
      Faff m v α β t ≤ ηc ^ m * (4602 / 10000000000 * Gval B W v α t) := by
  have hη0 : 0 ≤ ηc := by unfold ηc; norm_num
  intro m
  induction m with
  | zero =>
    intro v α β t _ ht0 ht1
    rw [Faff_zero, pow_zero, one_mul]
    have := (Gval_bounds hB W hW v α ht0 ht1).1
    linarith
  | succ m ih =>
    intro v α β t hβ ht0 ht1
    obtain ⟨vv, hvv⟩ := exists_w (m + B.k) v
    obtain ⟨aa, haa⟩ := exists_aa (m + B.p + 1) α β
    have hvv1 : ∀ d₀ : ℕ, (2 : ℤ) ∣ v - d₀ → 10 * vv d₀ ≡ v - d₀ [ZMOD 2 ^ (m + 1)] :=
      fun d h => (hvv d h).of_dvd (pow_dvd_pow 2 (by omega))
    have haa1 : ∀ d₀ h₀ : ℕ, (5 : ℤ) ∣ α - β * d₀ - h₀ →
        10 * aa d₀ h₀ ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (m + 1)] :=
      fun d h h5 => (haa d h h5).of_dvd (pow_dvd_pow 5 (by omega))
    have hvvk : ∀ d₀ : ℕ, (2 : ℤ) ∣ v - d₀ → 10 * vv d₀ ≡ v - d₀ [ZMOD 2 ^ B.k] :=
      fun d h => (hvv d h).of_dvd (pow_dvd_pow 2 (by omega))
    have haap : ∀ d₀ h₀ : ℕ, (5 : ℤ) ∣ α - β * d₀ - h₀ →
        10 * aa d₀ h₀ ≡ α - β * d₀ - h₀ [ZMOD 5 ^ (B.p + 1)] :=
      fun d h h5 => (haa d h h5).of_dvd (pow_dvd_pow 5 (by omega))
    rw [Faff_succ m v α β t vv aa hvv1 haa1]
    set K := ηc ^ m * (4602 / 10000000000) with hK
    have hK0 : 0 ≤ K := by positivity
    have hstep := one_step hB W hW hβ ht0 ht1 vv aa hvvk haap
    calc ∑ d₀ ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d₀ then ∑ h₀ ∈ range 10,
          (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
            Kf ((h₀ + t) / 10) / 10 * Faff m (vv d₀) (aa d₀ h₀) β ((h₀ + t) / 10) else 0) else 0)
        ≤ ∑ d₀ ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d₀ then ∑ h₀ ∈ range 10,
          (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
            K * (Kf ((h₀ + t) / 10) / 10 * Gval B W (vv d₀) (aa d₀ h₀) ((h₀ + t) / 10)) else 0)
              else 0) := by
          apply Finset.sum_le_sum
          intro d₀ _
          split_ifs
          · apply Finset.sum_le_sum
            intro h₀ hh₀
            rw [Finset.mem_range] at hh₀
            split_ifs
            · have ht' := t_shift_mem (w := 1) (z₁ := h₀) (by simpa using hh₀) ht0 ht1
              simp only [pow_one] at ht'
              have := ih (vv d₀) (aa d₀ h₀) β ((h₀ + t) / 10) hβ ht'.1 ht'.2
              have hKf : 0 ≤ Kf ((h₀ + t) / 10) / 10 := div_nonneg (Kf_nonneg _) (by norm_num)
              calc Kf ((h₀ + t) / 10) / 10 * Faff m (vv d₀) (aa d₀ h₀) β ((h₀ + t) / 10)
                  ≤ Kf ((h₀ + t) / 10) / 10 *
                    (ηc ^ m * (4602 / 10000000000 * Gval B W (vv d₀) (aa d₀ h₀) ((h₀ + t) / 10))) :=
                    mul_le_mul_of_nonneg_left this hKf
                _ = _ := by rw [hK]; ring
            · exact le_refl _
          · exact le_refl _
      _ = K * ∑ d₀ ∈ (Icc 1 9 : Finset ℕ), (if (2 : ℤ) ∣ v - d₀ then ∑ h₀ ∈ range 10,
          (if (5 : ℤ) ∣ α - β * d₀ - h₀ then
            Kf ((h₀ + t) / 10) / 10 * Gval B W (vv d₀) (aa d₀ h₀) ((h₀ + t) / 10) else 0) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d₀ _
          rw [mul_ite, mul_zero, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro h₀ _
          rw [mul_ite, mul_zero]
      _ ≤ K * (ηc * Gval B W v α t) := mul_le_mul_of_nonneg_left hstep hK0
      _ = ηc ^ (m + 1) * (4602 / 10000000000 * Gval B W v α t) := by rw [hK, pow_succ]; ring

/-! ### The symmetry `β ↦ -β` -/

/-- `C_m = 10 R_m = 11…10`. -/
def Cm (m : ℕ) : ℕ := 10 * repunit m

/-- The digit complement `a ↦ C_m - a` preserves zero-free words. -/
lemma comp_zfw : ∀ {m a : ℕ}, ZeroFreeWord m a → a ≤ Cm m ∧ ZeroFreeWord m (Cm m - a)
  | 0, a, ha => by
    have : a = 0 := (zeroFreeWord_zero_iff a).1 ha
    subst this
    exact ⟨by simp [Cm], by simp [Cm, repunit, zeroFreeWord_zero_iff]⟩
  | m + 1, a, ha => by
    rw [zeroFreeWord_succ] at ha
    obtain ⟨hd, ha'⟩ := ha
    obtain ⟨hle, hz⟩ := comp_zfw ha'
    have hC : Cm (m + 1) = 10 * Cm m + 10 := by unfold Cm; rw [repunit_succ]; ring
    have hdiv := Nat.div_add_mod a 10
    have hmod := Nat.mod_lt a (by norm_num : 0 < 10)
    refine ⟨by rw [hC]; omega, ?_⟩
    rw [zeroFreeWord_succ]
    have e1 : (Cm (m + 1) - a) % 10 = 10 - a % 10 := by rw [hC]; omega
    have e2 : (Cm (m + 1) - a) / 10 = Cm m - a / 10 := by rw [hC]; omega
    rw [e1, e2]
    exact ⟨by omega, hz⟩

lemma comp_comp {m a : ℕ} (ha : a ≤ Cm m) : Cm m - (Cm m - a) = a := by omega

/-- **The symmetry.** `F_m(v, α, β, t) = F_m(C_m - v, α - β C_m, -β, t)`. -/
theorem Faff_symm (m : ℕ) (v α β : ℤ) (t : ℝ) :
    Faff m v α β t = Faff m (Cm m - v) (α - β * Cm m) (-β) t := by
  unfold Faff
  apply Finset.sum_nbij' (fun a => Cm m - a) (fun a => Cm m - a)
  · intro a ha
    simp only [Finset.mem_filter, mem_zfw] at ha ⊢
    obtain ⟨hle, hz⟩ := comp_zfw ha.1
    refine ⟨hz, ?_⟩
    rw [Nat.cast_sub hle]
    exact (Int.ModEq.refl _).sub ha.2
  · intro a ha
    simp only [Finset.mem_filter, mem_zfw] at ha ⊢
    obtain ⟨hle, hz⟩ := comp_zfw ha.1
    refine ⟨hz, ?_⟩
    rw [Nat.cast_sub hle]
    have := (Int.ModEq.refl ((Cm m : ℕ) : ℤ)).sub ha.2
    simpa using this
  · intro a ha
    simp only [Finset.mem_filter, mem_zfw] at ha
    exact comp_comp (comp_zfw ha.1).1
  · intro a ha
    simp only [Finset.mem_filter, mem_zfw] at ha
    exact comp_comp (comp_zfw ha.1).1
  · intro a ha
    simp only [Finset.mem_filter, mem_zfw] at ha
    have hle := (comp_zfw ha.1).1
    apply Finset.sum_congr
    · apply Finset.filter_congr
      intro z _
      rw [Nat.cast_sub hle, show α - β * ((Cm m : ℕ) : ℤ) - -β * (((Cm m : ℕ) : ℤ) - a) =
        α - β * a by ring]
    · intro z _; rfl

/-! ### Coverage and admissibility -/

lemma ballOK_of_mem {B : Ball} (hB : B ∈ ballList) (h : ballsOk = true) : BallOK B ∧ B.p ≤ 5 := by
  unfold ballsOk at h
  rw [List.all_eq_true] at h
  have := h B hB
  simp only [decide_eq_true_eq] at this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
  exact ⟨⟨h1, h2, h3, h5, h6⟩, h4⟩

lemma cover_of {β : ℤ} (hβ : ¬ (5 : ℤ) ∣ β) (hcov : coverOk = true) (hballs : ballsOk = true) :
    ∃ B ∈ ballList, β ≡ B.b [ZMOD 5 ^ (B.p + 1)] ∨ -β ≡ B.b [ZMOD 5 ^ (B.p + 1)] := by
  have hpos : (0 : ℤ) < 15625 := by norm_num
  set r := (β % 15625).toNat with hr
  have hr' : (r : ℤ) = β % 15625 := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hrlt : r < 15625 := by
    have := Int.emod_lt_of_pos β hpos; omega
  have hr5 : r % 5 ≠ 0 := by omega
  unfold coverOk at hcov
  rw [List.all_eq_true] at hcov
  have := hcov r (List.mem_range.2 hrlt)
  simp only [Bool.or_eq_true, beq_iff_eq, hr5, false_or, List.any_eq_true] at this
  obtain ⟨B, hB, hBr⟩ := this
  obtain ⟨_, hp5⟩ := ballOK_of_mem hB hballs
  have hdvd : (5 : ℤ) ^ (B.p + 1) ∣ 15625 := by
    rw [show (15625 : ℤ) = 5 ^ 6 by norm_num]; exact pow_dvd_pow 5 (by omega)
  have hdvdN : 5 ^ (B.p + 1) ∣ 15625 := by
    rw [show (15625 : ℕ) = 5 ^ 6 by norm_num]; exact pow_dvd_pow 5 (by omega)
  have hβr : β ≡ r [ZMOD 5 ^ (B.p + 1)] := by
    rw [hr']; exact ((Int.mod_modEq β 15625).symm.of_dvd hdvd)
  refine ⟨B, hB, ?_⟩
  rcases hBr with h | h
  · left
    refine hβr.trans ?_
    have h' : r ≡ B.b [MOD 5 ^ (B.p + 1)] := h
    have := Int.natCast_modEq_iff.2 h'
    push_cast at this
    exact this
  · right
    have e1 : -β ≡ ((15625 - r : ℕ) : ℤ) [ZMOD 5 ^ (B.p + 1)] := by
      rw [Nat.cast_sub hrlt.le]
      push_cast
      have := (Int.modEq_zero_iff_dvd.2 hdvd).symm.sub hβr
      simpa using this
    refine e1.trans ?_
    have h' : 15625 - r ≡ B.b [MOD 5 ^ (B.p + 1)] := h
    have := Int.natCast_modEq_iff.2 h'
    push_cast at this
    rw [Nat.cast_sub hrlt.le] at this ⊢
    push_cast at this ⊢
    exact this

/-- **Certificate 4**, from the computation. -/
theorem certAffine_of (hall : ∀ B ∈ ballList, checkBall B (searchWitness B) = true)
    (hcov : coverOk = true) (hballs : ballsOk = true) : CertAffine (4602 / 1000) ηc := by
  intro m v α β t hβ ht0 ht1
  obtain ⟨B, hB, hcase⟩ := cover_of hβ hcov hballs
  obtain ⟨hOK, -⟩ := ballOK_of_mem hB hballs
  have hW := hall B hB
  have hη0 : 0 ≤ ηc := by unfold ηc; norm_num
  have key : ∀ v' α' β' : ℤ, β' ≡ B.b [ZMOD 5 ^ (B.p + 1)] →
      Faff m v' α' β' t ≤ 4602 / 1000 * ηc ^ m := by
    intro v' α' β' hβ'
    have h1 := ball_bound hOK _ hW m v' α' β' t hβ' ht0 ht1
    have h2 := (Gval_bounds hOK _ hW v' α' ht0 ht1).2
    have : 4602 / 10000000000 * Gval B (searchWitness B) v' α' t ≤ 4602 / 1000 := by linarith
    calc Faff m v' α' β' t ≤ ηc ^ m * (4602 / 10000000000 * Gval B (searchWitness B) v' α' t) := h1
      _ ≤ ηc ^ m * (4602 / 1000) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4602 / 1000 * ηc ^ m := by ring
  rcases hcase with h | h
  · exact key v α β h
  · rw [Faff_symm]
    exact key _ _ _ h

end ZeroFreePowers
