import ZeroFreePowers.Covering
import ZeroFreePowers.PolynomialInfinite

/-!
# Theorem 3.4: realizing allowed blocks with prescribed carries in actual powers of two

Fix `k ≥ 1` and a finite list of blocks `(w, p, c)`: a `w`-digit word `p` and a carry
`c < 2^k` for which the output `(2^k p + c) mod 10^w` is zero-free. There are infinitely many
`N` such that `2^N` contains these blocks, in order from the units upward, each preceded by a
spacer whose length `spacer k w` depends only on `k` and `w`; under multiplication by `2^k`
each block receives the carry `c`; and `2^(N+k)` has no zero from the units up to the top of
the image of the last block.

The proof builds an ancestor ending one block at a time (`append_block`), choosing each spacer
with Lemma 3.9 so that the spacer's output is zero-free and passes exactly the carry `c` into
the next block. Lemma 2.1 then places the finished ending in actual powers of two
(`exists_two_pow_mod_eq`).
-/

namespace ZeroFreePowers

/-! ### Every admissible ending occurs (Lemma 2.1, surjectivity) -/

lemma exists_two_pow_modEq_five {t u : ℕ} (ht : 1 ≤ t) (hu : ¬ 5 ∣ u) :
    ∃ e, 2 ^ e ≡ u [MOD 5 ^ t] := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ c % 5 = u % 5 := by
    rcases (by omega : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4) with h | h | h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨3, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  obtain ⟨ic, hic⟩ := exists_mul_modEq_one (e := 2 ^ c) (M := 5 ^ t) (Nat.one_le_pow _ _ (by norm_num))
    (Nat.Coprime.pow _ _ (by norm_num))
  have hw : u * ic ≡ 1 [MOD 5 ^ 1] := by
    have h1 : u ≡ 2 ^ c [MOD 5 ^ 1] := by rw [pow_one]; exact hc.symm
    have h2 : 2 ^ c * ic ≡ 1 [MOD 5 ^ 1] := hic.of_dvd (pow_dvd_pow 5 ht)
    exact (h1.mul_right ic).trans h2
  obtain ⟨y, -, hy⟩ := exists_pow_modEq (g := 16) (v := 1) (m := t - 1) (by norm_num) (by norm_num)
    (by show padicValNat 5 15 = 1; exact padicValNat_five_fifteen) le_rfl hw
  rw [show 1 + (t - 1) = t by omega] at hy
  refine ⟨c + 4 * y, ?_⟩
  calc 2 ^ (c + 4 * y) = 2 ^ c * 16 ^ y := by rw [pow_add, pow_mul]; norm_num
    _ ≡ 2 ^ c * (u * ic) [MOD 5 ^ t] := hy.mul_left _
    _ = (2 ^ c * ic) * u := by ring
    _ ≡ 1 * u [MOD 5 ^ t] := hic.mul_right u
    _ = u := one_mul u

/-- **Lemma 2.1 (surjectivity).** Every `t`-digit word divisible by `2^t` and prime to 5 is the
ending of `2^N` for arbitrarily large `N`. -/
lemma exists_two_pow_mod_eq {t a : ℕ} (N0 : ℕ) (ht : 1 ≤ t) (ha : a < 10 ^ t) (h2 : 2 ^ t ∣ a)
    (h5 : ¬ 5 ∣ a) : ∃ N, N0 ≤ N ∧ 2 ^ N % 10 ^ t = a := by
  obtain ⟨a', rfl⟩ := h2
  have ha'5 : ¬ 5 ∣ a' := fun h => h5 (Dvd.dvd.mul_left h _)
  have ha'lt : a' < 5 ^ t := by
    rw [← two_pow_mul_five_pow] at ha
    exact Nat.lt_of_mul_lt_mul_left ha
  obtain ⟨e, he⟩ := exists_two_pow_modEq_five ht ha'5
  have hP1 := one_le_period t
  refine ⟨t + e + period t * N0, by nlinarith, ?_⟩
  rw [two_pow_mod_ten_pow (by omega), show t + e + period t * N0 - t = e + period t * N0 by omega]
  congr 1
  have hP : 2 ^ period t ≡ 1 [MOD 5 ^ t] := (two_pow_modEq_one_iff ht).2 dvd_rfl
  have : 2 ^ (e + period t * N0) ≡ a' [MOD 5 ^ t] := by
    calc 2 ^ (e + period t * N0) = 2 ^ e * (2 ^ period t) ^ N0 := by rw [pow_add, pow_mul]
      _ ≡ a' * 1 ^ N0 [MOD 5 ^ t] := he.mul (hP.pow N0)
      _ = a' := by rw [one_pow, mul_one]
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt ha'lt]

/-! ### Installing one block -/

lemma ten_pow_pred_le_repunit {g : ℕ} (hg : 1 ≤ g) : 10 ^ (g - 1) ≤ repunit g := by
  have h9 := nine_mul_repunit g
  have h10 : 10 ^ g = 10 * 10 ^ (g - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- Splitting off the top `m` digits: for `Y < 10^n`, `(Y + 10^n Z) mod 10^(n+m) = Y + 10^n (Z mod 10^m)`. -/
lemma add_ten_pow_mul_mod {Y Z n m : ℕ} (hY : Y < 10 ^ n) :
    (Y + 10 ^ n * Z) % 10 ^ (n + m) = Y + 10 ^ n * (Z % 10 ^ m) := by
  have hZ := Nat.mod_add_div Z (10 ^ m)
  have hlt : Y + 10 ^ n * (Z % 10 ^ m) < 10 ^ (n + m) := by
    have h1 : 10 ^ n * (Z % 10 ^ m + 1) ≤ 10 ^ n * 10 ^ m :=
      Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity))
    rw [pow_add]; nlinarith
  calc (Y + 10 ^ n * Z) % 10 ^ (n + m)
      = (Y + 10 ^ n * (Z % 10 ^ m) + 10 ^ (n + m) * (Z / 10 ^ m)) % 10 ^ (n + m) := by
        congr 1
        conv_lhs => rw [← hZ]
        rw [pow_add]; ring
    _ = Y + 10 ^ n * (Z % 10 ^ m) := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

set_option maxHeartbeats 1000000 in
/-- **The step of Theorem 3.4.** Given an ancestor ending `a` of width `t`, divisible by `2^t`,
whose output under multiplication by `2^k` is zero-free, a spacer of length `g` and then the
block `p` (width `m`, carry `c`) can be installed above it. -/
lemma append_block {k t a m p c g : ℕ} (hp : p < 10 ^ m) (hc : c < 2 ^ k)
    (hzp : ZeroFreeWord m ((2 ^ k * p + c) % 10 ^ m)) (ha : a < 10 ^ t) (h2a : 2 ^ t ∣ a)
    (hz : ZeroFreeWord t (2 ^ k * a % 10 ^ t)) (hg : k + 2 ≤ g) (hcov : Covers g (m + k)) :
    ∃ a1, a1 < 10 ^ (t + g + m) ∧ 2 ^ (t + g + m) ∣ a1 ∧ a1 % 10 ^ t = a ∧
      ZeroFreeWord (t + g + m) (2 ^ k * a1 % 10 ^ (t + g + m)) ∧
      a1 / 10 ^ (t + g) % 10 ^ m = p ∧ carryIn (2 ^ k) (t + g) a1 0 = c := by
  set M := 2 ^ k with hMdef
  have hMpos : 0 < M := by positivity
  have hT : 0 < 10 ^ t := by positivity
  have hG : 0 < 10 ^ g := by positivity
  have e3 : 10 ^ (t + g) = 10 ^ t * 10 ^ g := pow_add _ _ _
  -- the carry `v` out of the ending, and its lower output digits `L`
  set v := M * a / 10 ^ t with hvdef
  set L := M * a % 10 ^ t with hLdef
  have hv : v < M := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm (10 ^ t)]; exact Nat.mul_lt_mul_of_pos_left ha hMpos)
  have hMa : M * a = L + 10 ^ t * v := (Nat.mod_add_div _ _).symm
  have hL : L < 10 ^ t := Nat.mod_lt _ hT
  obtain ⟨a0, ha0⟩ := h2a
  -- `q ≡ -a0 / 5^t (mod 2^(g+m))`
  set P := 2 ^ (g + m) with hPdef
  have hPpos : 0 < P := by positivity
  obtain ⟨i5, hi5⟩ := exists_mul_modEq_one (e := 5 ^ t) (M := P) Nat.one_le_two_pow
    (Nat.Coprime.pow _ _ (by norm_num))
  set q := (P - a0 % P) * i5 with hqdef
  have hq5 : 5 ^ t * q + a0 ≡ 0 [MOD P] := by
    have h1 : 5 ^ t * q ≡ P - a0 % P [MOD P] := by
      calc 5 ^ t * q = (5 ^ t * i5) * (P - a0 % P) := by rw [hqdef]; ring
        _ ≡ 1 * (P - a0 % P) [MOD P] := hi5.mul_right _
        _ = P - a0 % P := one_mul _
    have h2 := h1.add (Nat.mod_modEq a0 P).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hPpos).le] at h2
    exact h2.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  -- the spacer `S`: zero-free, with `S + (M p + c) 10^g ≡ v + M q (mod 2^(g+m+k))`
  set X := (M * p + c) * 10 ^ g with hXdef
  set Q := 2 ^ (g + (m + k)) with hQdef
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  obtain ⟨S, hS, hSt⟩ := hcov (v + M * q + (Q - 1) * X)
  have hSX : S + X ≡ v + M * q [MOD Q] := by
    refine (hSt.add_right X).trans ?_
    unfold Nat.ModEq
    rw [show v + M * q + (Q - 1) * X + X = v + M * q + Q * X by
      rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ1],
      Nat.add_mul_mod_self_left]
  have hMQ : Q = M * P := by rw [hQdef, hMdef, hPdef, ← pow_add]; congr 1; ring
  -- `S ≥ 10^(g-1) > v`
  have hSlow : 10 ^ (g - 1) ≤ S := (ten_pow_pred_le_repunit (by omega)).trans hS.repunit_le
  have hMg : M ≤ 10 ^ (g - 1) :=
    (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- `B = (c 10^g + S - v) / M`
  have hcongM : c * 10 ^ g + S ≡ v [MOD M] := by
    have h1 : S + X ≡ v + M * q [MOD M] := hSX.of_dvd ⟨P, hMQ⟩
    rw [show S + X = (c * 10 ^ g + S) + M * (p * 10 ^ g) by rw [hXdef]; ring] at h1
    unfold Nat.ModEq at h1 ⊢
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
  obtain ⟨B, hB⟩ : M ∣ c * 10 ^ g + S - v := (Nat.modEq_iff_dvd' (by omega)).1 hcongM.symm
  have hMB : M * B + v = c * 10 ^ g + S := by omega
  have hBlt : B < 10 ^ g := by
    have h1 : (c + 1) * 10 ^ g ≤ M * 10 ^ g := Nat.mul_le_mul_right _ hc
    have h2 := hS.lt
    have h3 : M * B < M * 10 ^ g := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- `B + p 10^g ≡ q (mod 2^(g+m))`
  have hBq : B + p * 10 ^ g ≡ q [MOD P] := by
    have h1 : (M * B + v) + M * (p * 10 ^ g) ≡ v + M * q [MOD Q] := by
      rw [hMB, show c * 10 ^ g + S + M * (p * 10 ^ g) = S + X by rw [hXdef]; ring]
      exact hSX
    rw [show M * B + v + M * (p * 10 ^ g) = v + M * (B + p * 10 ^ g) by ring] at h1
    have h2 := Nat.ModEq.add_left_cancel' v h1
    rw [hMQ] at h2
    exact Nat.ModEq.mul_left_cancel' hMpos.ne' h2
  -- facts about the pieces of the new ending
  have hlow : a + 10 ^ t * B < 10 ^ (t + g) := by
    have h1 : 10 ^ t * (B + 1) ≤ 10 ^ t * 10 ^ g := Nat.mul_le_mul_left _ hBlt
    rw [e3]; linarith
  have hLS : L + 10 ^ t * S < 10 ^ (t + g) := by
    have h1 : 10 ^ t * (S + 1) ≤ 10 ^ t * 10 ^ g := Nat.mul_le_mul_left _ hS.lt
    rw [e3]; linarith
  set a1 := a + 10 ^ t * (B + 10 ^ g * p) with ha1def
  have ha1split : a1 = (a + 10 ^ t * B) + 10 ^ (t + g) * p := by rw [ha1def, e3]; ring
  have hMaB : M * (a + 10 ^ t * B) = (L + 10 ^ t * S) + 10 ^ (t + g) * c := by
    calc M * (a + 10 ^ t * B) = M * a + 10 ^ t * (M * B) := by ring
      _ = L + 10 ^ t * (M * B + v) := by rw [hMa]; ring
      _ = L + 10 ^ t * (c * 10 ^ g + S) := by rw [hMB]
      _ = (L + 10 ^ t * S) + 10 ^ (t + g) * c := by rw [e3]; ring
  refine ⟨a1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `a1 < 10^(t+g+m)`
    have h2 : 10 ^ (t + g) * (p + 1) ≤ 10 ^ (t + g) * 10 ^ m := Nat.mul_le_mul_left _ hp
    rw [ha1split, pow_add 10 (t + g) m]
    linarith
  · -- divisibility by `2^(t+g+m)`
    have h1 : a0 + 5 ^ t * (B + 10 ^ g * p) ≡ 0 [MOD P] := by
      have := (hBq.mul_left (5 ^ t)).add_right a0
      rw [show 5 ^ t * (B + p * 10 ^ g) + a0 = a0 + 5 ^ t * (B + 10 ^ g * p) by ring] at this
      exact this.trans hq5
    obtain ⟨j, hj⟩ := Nat.modEq_zero_iff_dvd.1 h1
    refine ⟨j, ?_⟩
    calc a1 = 2 ^ t * (a0 + 5 ^ t * (B + 10 ^ g * p)) := by
          rw [ha1def, ha0, ← two_pow_mul_five_pow t]; ring
      _ = 2 ^ t * (P * j) := by rw [hj]
      _ = 2 ^ (t + g + m) * j := by
          rw [hPdef, ← mul_assoc, ← pow_add, show t + (g + m) = t + g + m by ring]
  · -- the lower digits are unchanged
    rw [ha1def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · -- the output is zero-free: `L`, then `S`, then the block's output
    have hout : M * a1 = (L + 10 ^ t * S) + 10 ^ (t + g) * (M * p + c) := by
      rw [ha1split, mul_add, hMaB]; ring
    rw [hout, add_ten_pow_mul_mod hLS]
    exact (hz.concat hS).concat hzp
  · -- the block's digits
    rw [ha1split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
      Nat.mod_eq_of_lt hp]
  · -- the carry into the block is `c`
    have hmod : a1 % 10 ^ (t + g) = a + 10 ^ t * B := by
      rw [ha1split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
    unfold carryIn
    rw [hmod, add_zero, hMaB, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hLS,
      zero_add]

/-! ### Installing a list of blocks -/

/-- A block to install: width `w`, digits `p`, and incoming carry `c`. -/
structure Block where
  w : ℕ
  p : ℕ
  c : ℕ

/-- The block is a `w`-digit word whose output under `2^k` with carry `c` is zero-free. -/
def Block.Valid (k : ℕ) (B : Block) : Prop :=
  B.p < 10 ^ B.w ∧ B.c < 2 ^ k ∧ ZeroFreeWord B.w ((2 ^ k * B.p + B.c) % 10 ^ B.w)

/-- The spacer length below a block of width `w`: it depends only on `k` and `w`. -/
noncomputable def spacer (k w : ℕ) : ℕ := max (k + 2) (Classical.choose (exists_covers (w + k)))

lemma spacer_spec (k w : ℕ) : k + 2 ≤ spacer k w ∧ Covers (spacer k w) (w + k) :=
  ⟨le_max_left _ _, Classical.choose_spec (exists_covers (w + k)) _ (le_max_right _ _)⟩

/-- The top position after installing blocks of widths `ws` above position `t`. -/
noncomputable def topAfter (k : ℕ) : List ℕ → ℕ → ℕ
  | [], t => t
  | w :: ws, t => topAfter k ws (t + spacer k w + w)

/-- `Placed k x bs t`: above position `t`, the blocks `bs` occur in `x` from the units upward,
each after a spacer of length `spacer k w`, and under multiplication by `2^k` each receives its
prescribed carry. -/
noncomputable def Placed (k x : ℕ) : List Block → ℕ → Prop
  | [], _ => True
  | B :: bs, t => x / 10 ^ (t + spacer k B.w) % 10 ^ B.w = B.p ∧
      carryIn (2 ^ k) (t + spacer k B.w) x 0 = B.c ∧ Placed k x bs (t + spacer k B.w + B.w)

lemma carryIn_mod {M i j x c : ℕ} (hij : i ≤ j) : carryIn M i (x % 10 ^ j) c = carryIn M i x c := by
  unfold carryIn
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hij)]

/-- The induction over the list of blocks. -/
lemma build {k : ℕ} : ∀ (bs : List Block) (t a : ℕ), (∀ B ∈ bs, B.Valid k) →
    a < 10 ^ t → 2 ^ t ∣ a → ZeroFreeWord t (2 ^ k * a % 10 ^ t) →
    ∃ a', a' < 10 ^ topAfter k (bs.map Block.w) t ∧ 2 ^ topAfter k (bs.map Block.w) t ∣ a' ∧
      ZeroFreeWord (topAfter k (bs.map Block.w) t)
        (2 ^ k * a' % 10 ^ topAfter k (bs.map Block.w) t) ∧
      t ≤ topAfter k (bs.map Block.w) t ∧ a' % 10 ^ t = a ∧
      ∀ x, x % 10 ^ topAfter k (bs.map Block.w) t = a' → Placed k x bs t := by
  intro bs
  induction bs with
  | nil =>
    intro t a _ ha h2a hz
    exact ⟨a, ha, h2a, hz, le_rfl, Nat.mod_eq_of_lt ha, fun _ _ => trivial⟩
  | cons B bs ih =>
    intro t a hv ha h2a hz
    obtain ⟨hp, hc, hzp⟩ := hv B List.mem_cons_self
    obtain ⟨hg, hcov⟩ := spacer_spec k B.w
    obtain ⟨a1, ha1, h2a1, hlow1, hz1, hdig1, hcar1⟩ :=
      append_block hp hc hzp ha h2a hz hg hcov
    obtain ⟨a', ha', h2a', hz', hle, hlow', hplace⟩ :=
      ih (t + spacer k B.w + B.w) a1 (fun B' hB' => hv B' (List.mem_cons_of_mem _ hB'))
        ha1 h2a1 hz1
    simp only [List.map_cons, topAfter]
    refine ⟨a', ha', h2a', hz', by omega, ?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd a' (pow_dvd_pow 10 (show t ≤ t + spacer k B.w + B.w by omega)),
        hlow', hlow1]
    · intro x hx
      have hx1 : x % 10 ^ (t + spacer k B.w + B.w) = a1 := by
        rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 10 hle), hx, hlow']
      refine ⟨?_, ?_, hplace x hx⟩
      · rw [← mod_pow_div_pow_mod (m := x) (n := t + spacer k B.w + B.w) le_rfl, hx1, hdig1]
      · rw [← carryIn_mod (j := t + spacer k B.w + B.w) (by omega), hx1, hcar1]

/-- **Theorem 3.4.** For `k ≥ 1` and a finite list of valid blocks, there are infinitely many
`N` such that `2^N` contains the blocks from the units upward, separated by spacers whose lengths
depend only on `k` and the block widths, each block receiving its prescribed carry under
multiplication by `2^k`, and such that `2^(N+k)` has no zero among its digits from the units up
to the top of the image of the last block. -/
theorem realization {k : ℕ} (hk : 1 ≤ k) (bs : List Block) (hbs : ∀ B ∈ bs, B.Valid k)
    (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ Placed k (2 ^ N) bs 0 ∧
      ZeroFreeWord (topAfter k (bs.map Block.w) 0)
        (2 ^ (N + k) % 10 ^ topAfter k (bs.map Block.w) 0) := by
  obtain ⟨a, ha, h2a, hz, -, -, hplace⟩ :=
    build bs 0 0 hbs (by norm_num) (by simp) (by simp [zeroFreeWord_zero_iff])
  set T := topAfter k (bs.map Block.w) 0 with hTdef
  obtain ⟨N, hN, hNa⟩ : ∃ N, N0 ≤ N ∧ 2 ^ N % 10 ^ T = a := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · refine ⟨N0, le_rfl, ?_⟩
      rw [hT] at ha ⊢
      simp at ha ⊢
      omega
    · refine exists_two_pow_mod_eq N0 hT ha h2a fun h5 => ?_
      have hd0 := hz.2 0 hT
      rw [digit_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))] at hd0
      apply hd0
      have h10 : 2 * 5 ∣ 2 ^ k * a := Nat.mul_dvd_mul (dvd_pow_self 2 (by omega)) h5
      exact Nat.mod_eq_zero_of_dvd h10
  refine ⟨N, hN, hplace _ hNa, ?_⟩
  rw [pow_add, Nat.mul_comm (2 ^ N), ← Nat.mul_mod_mod, hNa]
  exact hz

/-- The example after Theorem 3.4: the block `138` three doublings back with carry `7`. -/
example : 2 ^ 1838 % 10 ^ 6 = 138944 ∧ 2 ^ 1841 % 10 ^ 6 = 111552 ∧
    (8 * 138 + 7) % 10 ^ 3 = 111 := by decide +kernel

end ZeroFreePowers
