import ZeroFreePowers.Progression

/-!
# Corollary 4.3: every decimal word in every exponent progression

Fix `h ≥ 1`, `a ≥ 0` and `d ≥ 1`, put `v = 1 + ν₅(d)` and let `m` be the least integer with
`10^h ≤ 5^m`. Among the powers `2^(a + t d)` with `0 ≤ t < 20 · 10^h`, every decimal word of
length `h` (leading zeros allowed) occurs in the positions `v + m - h, …, v + m - 1`
(counted from `0` at the units), and these positions are actual digits. In particular every
progression of `20 · 10^h` exponents contains a power with `h` consecutive decimal zeros.

Along `t = 4(m+1) + 4s`, `s < 5^m`, the `m`-digit blocks above the last `v` digits are `5^m`
distinct numbers in one class modulo `2^m` (`block_injective`, `block_modEq`), so they are the
whole class. An interval of length `10^(m-h) ≥ 2^m` meets every class modulo `2^m`.
-/

namespace ZeroFreePowers

lemma exists_ten_pow_le_five_pow (h : ℕ) : ∃ m, 10 ^ h ≤ 5 ^ m :=
  ⟨2 * h, by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) h⟩

/-- `wordWidth h`: the least `m` with `10^h ≤ 5^m`. -/
def wordWidth (h : ℕ) : ℕ := Nat.find (exists_ten_pow_le_five_pow h)

lemma ten_pow_le_five_pow_wordWidth (h : ℕ) : 10 ^ h ≤ 5 ^ wordWidth h :=
  Nat.find_spec (exists_ten_pow_le_five_pow h)

lemma wordWidth_le (h : ℕ) : wordWidth h ≤ 2 * h :=
  Nat.find_min' (exists_ten_pow_le_five_pow h)
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) h)

lemma lt_wordWidth {h : ℕ} (hh : 1 ≤ h) : h < wordWidth h := by
  by_contra hle
  push Not at hle
  have h1 : 5 ^ wordWidth h ≤ 5 ^ h := Nat.pow_le_pow_right (by norm_num) hle
  have h2 : 5 ^ h < 10 ^ h := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have := ten_pow_le_five_pow_wordWidth h
  omega

lemma five_pow_wordWidth_lt {h : ℕ} (hh : 1 ≤ h) : 5 ^ wordWidth h < 5 * 10 ^ h := by
  have hm := lt_wordWidth hh
  have hmin : ¬ 10 ^ h ≤ 5 ^ (wordWidth h - 1) :=
    Nat.find_min (exists_ten_pow_le_five_pow h) (show wordWidth h - 1 < wordWidth h by omega)
  rw [show wordWidth h = (wordWidth h - 1) + 1 by omega, pow_succ]
  omega

lemma two_mul_add_one_le_five_pow (h : ℕ) : 2 * h + 1 ≤ 5 ^ (h + 1) := by
  induction h with
  | zero => norm_num
  | succ h ih => rw [pow_succ]; omega

/-- The index bound `4 (m + 1) + 4 · 5^m ≤ 20 · 10^h`. -/
lemma index_bound {h : ℕ} (hh : 1 ≤ h) : 4 * (wordWidth h + 1) + 4 * 5 ^ wordWidth h ≤ 20 * 10 ^ h := by
  set m := wordWidth h with hmdef
  have hm1 := lt_wordWidth hh
  have hm2 := wordWidth_le h
  have hlt := five_pow_wordWidth_lt hh
  rw [← hmdef] at hm1 hm2 hlt
  -- `5 · 10^h - 5^m` is a positive multiple of `5^(h+1)`
  have hA : 5 * 10 ^ h = 5 ^ (h + 1) * 2 ^ h := by
    rw [← two_pow_mul_five_pow, pow_succ]; ring
  have hB : 5 ^ m = 5 ^ (h + 1) * 5 ^ (m - (h + 1)) := by rw [← pow_add]; congr 1; omega
  have hpos : 5 ^ (m - (h + 1)) < 2 ^ h := by
    have : 5 ^ (h + 1) * 5 ^ (m - (h + 1)) < 5 ^ (h + 1) * 2 ^ h := by rw [← hA, ← hB]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left this
  have hgap : 5 ^ m + 5 ^ (h + 1) ≤ 5 * 10 ^ h := by
    rw [hA, hB]
    have : 5 ^ (h + 1) * (5 ^ (m - (h + 1)) + 1) ≤ 5 ^ (h + 1) * 2 ^ h :=
      Nat.mul_le_mul_left _ (by omega)
    linarith [this]
  have hsmall : 2 * h + 1 ≤ 5 ^ (h + 1) := two_mul_add_one_le_five_pow h
  omega

/-- `1 + ν₅(d) ≤ d` for `d ≥ 1`. -/
lemma one_add_padicValNat_le {d : ℕ} (hd : 1 ≤ d) : 1 + padicValNat 5 d ≤ d := by
  have h5 : 5 ^ padicValNat 5 d ≤ d := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have : padicValNat 5 d < 5 ^ padicValNat 5 d := Nat.lt_pow_self (by norm_num)
  omega

/-- Some number in `[P, P + M)` lies in a prescribed class modulo `M`. -/
lemma exists_add_mod_eq {P M β : ℕ} (hM : 0 < M) (hβ : β < M) : ∃ c, c < M ∧ (P + c) % M = β := by
  have hr : P % M < M := Nat.mod_lt _ hM
  have hsplit : ∀ c, (P + c) % M = (P % M + c) % M := fun c => by
    conv_lhs => rw [← Nat.mod_add_div P M]
    rw [show P % M + M * (P / M) + c = P % M + c + M * (P / M) by ring, Nat.add_mul_mod_self_left]
  by_cases hle : P % M ≤ β
  · refine ⟨β - P % M, by omega, ?_⟩
    rw [hsplit, show P % M + (β - P % M) = β by omega, Nat.mod_eq_of_lt hβ]
  · refine ⟨β + M - P % M, by omega, ?_⟩
    rw [hsplit, show P % M + (β + M - P % M) = β + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hβ]

/-- **Corollary 4.3.** Every decimal word `W` of length `h` occurs in the positions
`v + m - h, …, v + m - 1` of some `2^(a + t d)` with `t < 20 · 10^h`, where `v = 1 + ν₅(d)`
and `m = wordWidth h`, and these positions are actual digits. -/
theorem exists_word_in_progression {h a d W : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) (hW : W < 10 ^ h) :
    ∃ t, t < 20 * 10 ^ h ∧
      2 ^ (a + t * d) / 10 ^ (1 + padicValNat 5 d + wordWidth h - h) % 10 ^ h = W ∧
      10 ^ (1 + padicValNat 5 d + wordWidth h) ≤ 2 ^ (a + t * d) := by
  classical
  set m := wordWidth h with hmdef
  set v := 1 + padicValNat 5 d with hvdef
  have hm1 : h < m := lt_wordWidth hh
  have hvd : v ≤ d := one_add_padicValNat_le hd
  -- the progression `n + s D` with `D = 4 d`, starting at the index `t₀ = 4 (m + 1)`
  set D := 4 * d with hDdef
  set n := a + 4 * (m + 1) * d with hndef
  have hD : 1 ≤ D := by omega
  have h5 : 5 ∣ 2 ^ D - 1 := five_dvd_two_pow_four_mul_sub_one d
  have hv : padicValNat 5 (2 ^ D - 1) = v := v_eq hd
  have hnlen : 4 * (v + m) ≤ n := by
    have : (m + 1) * d ≥ v + m := by nlinarith
    nlinarith
  have hn : v + m ≤ n := by omega
  set f := fun s => block v m (2 ^ (n + s * D)) with hf
  have hinj : Set.InjOn f ↑(Finset.range (5 ^ m)) := fun s hs s' hs' h =>
    block_injective hD h5 hv hn (by simpa using hs) (by simpa using hs') h
  -- the class of the blocks modulo `2^m`
  set β := f 0 % 2 ^ m with hβdef
  have hM : 0 < 2 ^ m := by positivity
  set Cl := (Finset.range (10 ^ m)).filter (fun x => x % 2 ^ m = β) with hCl
  have hsub : (Finset.range (5 ^ m)).image f ⊆ Cl := by
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    simp only [hCl, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have := block_modEq hD h5 hv hn s
    unfold Nat.ModEq at this
    rw [hβdef, hf]
    simpa using this
  have hcardCl : Cl.card ≤ 5 ^ m := by
    have := Finset.card_le_card_of_injOn (fun x => x / 2 ^ m) (t := Finset.range (5 ^ m))
      (s := Cl) ?_ ?_
    · simpa using this
    · intro x hx
      simp only [hCl, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm, two_pow_mul_five_pow]
      exact hx.1
    · intro x hx x' hx' h
      simp only [hCl, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hx'
      have e1 := Nat.div_add_mod x (2 ^ m)
      have e2 := Nat.div_add_mod x' (2 ^ m)
      simp only at h
      rw [hx.2, h] at e1
      rw [hx'.2] at e2
      omega
  have hcardI : ((Finset.range (5 ^ m)).image f).card = 5 ^ m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcardI]; exact hcardCl)
  -- the target block `b = W · 10^(m-h) + c`, with `c < 2^m ≤ 10^(m-h)` fixing the class
  have h2m : 2 ^ m ≤ 10 ^ (m - h) := by
    have h1 : 2 ^ m * 10 ^ h ≤ 2 ^ m * 5 ^ m := Nat.mul_le_mul_left _ (ten_pow_le_five_pow_wordWidth h)
    rw [two_pow_mul_five_pow, show 10 ^ m = 10 ^ (m - h) * 10 ^ h by rw [← pow_add]; congr 1; omega]
      at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  obtain ⟨c, hc, hcmod⟩ := exists_add_mod_eq (P := W * 10 ^ (m - h)) hM (Nat.mod_lt _ hM)
  set b := W * 10 ^ (m - h) + c with hbdef
  have hbW : b / 10 ^ (m - h) = W := by
    rw [hbdef, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hblt : b < 10 ^ m := by
    have : (W + 1) * 10 ^ (m - h) ≤ 10 ^ h * 10 ^ (m - h) := Nat.mul_le_mul_right _ hW
    rw [← pow_add, show h + (m - h) = m by omega] at this
    rw [hbdef]
    nlinarith
  have hbmem : b ∈ (Finset.range (5 ^ m)).image f := by
    rw [heq]
    simp only [hCl, Finset.mem_filter, Finset.mem_range]
    exact ⟨hblt, hcmod⟩
  obtain ⟨s, hs, hfs⟩ := Finset.mem_image.1 hbmem
  rw [Finset.mem_range] at hs
  refine ⟨4 * (m + 1) + 4 * s, ?_, ?_, ?_⟩
  · have := index_bound hh
    rw [← hmdef] at this
    omega
  · have hexp : a + (4 * (m + 1) + 4 * s) * d = n + s * D := by rw [hndef, hDdef]; ring
    rw [hexp]
    -- the word is the top `h` digits of the block
    have hwin : 2 ^ (n + s * D) / 10 ^ (v + m - h) % 10 ^ h = f s / 10 ^ (m - h) := by
      rw [hf]
      simp only [block]
      rw [show 10 ^ m = 10 ^ (m - h) * 10 ^ h by rw [← pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
        show v + (m - h) = v + m - h by omega]
    rw [hwin, hfs, hbW]
  · apply ten_pow_le_two_pow
    nlinarith

/-- **Corollary 4.3 (zeros).** Every progression of `20 · 10^h` exponents contains a power with
`h` consecutive decimal zeros, at actual digit positions. -/
theorem exists_zeros_in_progression {h a d : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) :
    ∃ t, t < 20 * 10 ^ h ∧ ∃ i, 10 ^ (i + h) ≤ 2 ^ (a + t * d) ∧
      2 ^ (a + t * d) / 10 ^ i % 10 ^ h = 0 := by
  obtain ⟨t, ht, hw, hlen⟩ := exists_word_in_progression (a := a) (W := 0) hh hd (by positivity)
  refine ⟨t, ht, _, ?_, hw⟩
  have hm := lt_wordWidth hh
  rw [show 1 + padicValNat 5 d + wordWidth h - h + h = 1 + padicValNat 5 d + wordWidth h by omega]
  exact hlen

end ZeroFreePowers
