import ZeroFreePowers.Basic

/-!
# Certificate 1: fibres of zero-free words over residues modulo powers of two

For `m ≥ 0` and an integer `v`, `fib m v` (the paper's `f_m(v)`) is the number of zero-free
`m`-digit words congruent to `v` modulo `2^m`. Removing the units digit gives the recursion
`f_{m+1}(v) = ∑_{d ≡ v (2)} f_m((v - d)/10)`, where the division is taken modulo `2^m`
(`fib_succ`). The recursion is positive, so a one-step ratio bound at one level propagates to
all higher levels (`fib_ratio_upper`, `fib_ratio_lower`).

**Certificate 1.** `f_12(v) ≤ λ f_11(v)` and `f_12(v) ≥ λ₋ f_11(v)` for all `v`, where
`λ = 61396890/13643749` and `λ₋ = 61396851/13643749`. The tables of `f_11` and `f_12` are
computed and compared by the kernel (`check_fib`).

Consequences: `f_m(v) ≤ 10^11 λ^m` for all `m` and `v` (`fib_le`), and `f_m(v) ≥ λ₋^(m-11)` for
`m ≥ 11` (`fib_ge`). In particular `E_m = f_m(0)` satisfies both bounds.
-/

namespace ZeroFreePowers

/-- `fib m v`, the paper's `f_m(v)`: the number of zero-free `m`-digit words congruent to `v`
modulo `2^m`. -/
def fib (m : ℕ) (v : ℤ) : ℕ :=
  ((Finset.range (10 ^ m)).filter fun a => ZeroFreeWord m a ∧ (a : ℤ) ≡ v [ZMOD 2 ^ m]).card

lemma fib_congr {m : ℕ} {v v' : ℤ} (h : v ≡ v' [ZMOD 2 ^ m]) : fib m v = fib m v' := by
  unfold fib
  congr 1
  apply Finset.filter_congr
  intro a _
  exact ⟨fun h1 => ⟨h1.1, h1.2.trans h⟩, fun h1 => ⟨h1.1, h1.2.trans h.symm⟩⟩

lemma fib_le_ten_pow (m : ℕ) (v : ℤ) : fib m v ≤ 10 ^ m := by
  unfold fib
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `10 a ≡ 10 w (mod 2^(m+1))` exactly when `a ≡ w (mod 2^m)`. -/
lemma ten_mul_modEq_iff {m : ℕ} {a w : ℤ} :
    10 * a ≡ 10 * w [ZMOD 2 ^ (m + 1)] ↔ a ≡ w [ZMOD 2 ^ m] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hc : IsCoprime ((2 : ℤ) ^ m) 5 :=
    IsCoprime.pow_left (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  constructor
  · intro h
    have h' : (2 : ℤ) * 2 ^ m ∣ 2 * (5 * (w - a)) := by
      rw [pow_succ] at h
      convert h using 1 <;> ring
    exact hc.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h')
  · intro h
    rw [pow_succ]
    have : (2 : ℤ) ^ m * 2 ∣ (w - a) * 10 := mul_dvd_mul h (by norm_num)
    convert this using 1
    ring

/-- The words with units digit `d` correspond to the words one digit shorter. -/
lemma card_digit_fiber (m : ℕ) (v w : ℤ) {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hw : 10 * w ≡ v - d [ZMOD 2 ^ (m + 1)]) :
    (((Finset.range (10 ^ (m + 1))).filter fun a =>
        ZeroFreeWord (m + 1) a ∧ (a : ℤ) ≡ v [ZMOD 2 ^ (m + 1)]).filter
          fun a => a % 10 = d).card = fib m w := by
  symm
  unfold fib
  apply Finset.card_nbij' (fun a => d + 10 * a) (fun a => a / 10)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨hlt, hz, hmod⟩ := ha
    have h1 : (d + 10 * a) % 10 = d := by omega
    have h2 : (d + 10 * a) / 10 = a := by omega
    refine ⟨⟨?_, ?_, ?_⟩, h1⟩
    · rw [pow_succ]; omega
    · rw [zeroFreeWord_succ, h1, h2]; exact ⟨by omega, hz⟩
    · have h3 : 10 * (a : ℤ) ≡ 10 * w [ZMOD 2 ^ (m + 1)] := ten_mul_modEq_iff.2 hmod
      have h4 := (h3.trans hw).add_left (d : ℤ)
      push_cast
      simpa using h4
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨⟨hlt, hz, hmod⟩, hd⟩ := ha
    rw [zeroFreeWord_succ] at hz
    refine ⟨?_, hz.2, ?_⟩
    · rw [pow_succ] at hlt; omega
    · apply ten_mul_modEq_iff.1
      have ha' : (a : ℤ) = d + 10 * ((a / 10 : ℕ) : ℤ) := by push_cast; omega
      have h5 : 10 * ((a / 10 : ℕ) : ℤ) ≡ v - d [ZMOD 2 ^ (m + 1)] := by
        have h6 := hmod.sub_right (d : ℤ)
        rw [ha'] at h6
        simpa using h6
      exact h5.trans hw.symm
  · intro a _
    simp only
    omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha
    simp only
    omega

/-- A solution of `10 w ≡ v - d (mod 2^(m+1))` exists for each `d ≡ v (mod 2)`. -/
lemma exists_w (m : ℕ) (v : ℤ) :
    ∃ w : ℕ → ℤ, ∀ d : ℕ, (2 : ℤ) ∣ v - d → 10 * w d ≡ v - d [ZMOD 2 ^ (m + 1)] := by
  have hc : IsCoprime (5 : ℤ) (2 ^ m) :=
    IsCoprime.pow_right (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  obtain ⟨x, y, hxy⟩ := hc
  refine ⟨fun d => (v - d) / 2 * x, fun d hd => ?_⟩
  obtain ⟨u, hu⟩ := hd
  simp only [hu, Int.mul_ediv_cancel_left u two_ne_zero]
  rw [Int.modEq_iff_dvd]
  refine ⟨u * y, ?_⟩
  rw [pow_succ]
  linear_combination (-2 * u) * hxy

/-- **The fibre recursion.** Removing the units digit. -/
lemma fib_succ (m : ℕ) (v : ℤ) (w : ℕ → ℤ)
    (hw : ∀ d : ℕ, d ∈ (Finset.Icc 1 9 : Finset ℕ) → (2 : ℤ) ∣ v - d →
      10 * w d ≡ v - d [ZMOD 2 ^ (m + 1)]) :
    fib (m + 1) v = ∑ d ∈ (Finset.Icc 1 9 : Finset ℕ), if (2 : ℤ) ∣ v - d then fib m (w d) else 0 := by
  conv_lhs => unfold fib
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => a % 10) (t := (Finset.Icc 1 9 : Finset ℕ))]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_Icc.1 hd
    split_ifs with h2
    · exact card_digit_fiber m v (w d) hd'.1 hd'.2 (hw d hd h2)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hda
      simp only [Finset.mem_filter] at ha
      apply h2
      have h1 : (2 : ℤ) ∣ v - a :=
        (dvd_pow_self 2 (by omega : m + 1 ≠ 0)).trans (Int.ModEq.dvd ha.2.2)
      omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    have := (zeroFreeWord_succ.1 ha.2.1).1
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega

/-- One-step upper ratio bounds propagate upward. -/
theorem fib_ratio_upper {P Q M : ℕ} (hbase : ∀ v : ℤ, Q * fib (M + 1) v ≤ P * fib M v) :
    ∀ m, M ≤ m → ∀ v : ℤ, Q * fib (m + 1) v ≤ P * fib m v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m _ ih =>
    intro v
    obtain ⟨w, hw⟩ := exists_w (m + 1) v
    have hw' : ∀ d : ℕ, d ∈ (Finset.Icc 1 9 : Finset ℕ) → (2 : ℤ) ∣ v - d →
        10 * w d ≡ v - d [ZMOD 2 ^ (m + 1)] := by
      intro d _ hd
      have h := hw d hd
      rw [pow_succ] at h
      exact h.of_mul_right 2
    rw [fib_succ (m + 1) v w (fun d _ hd => hw d hd), fib_succ m v w hw', Finset.mul_sum,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    split_ifs
    · exact ih (w d)
    · simp

/-- One-step lower ratio bounds propagate upward. -/
theorem fib_ratio_lower {P Q M : ℕ} (hbase : ∀ v : ℤ, P * fib M v ≤ Q * fib (M + 1) v) :
    ∀ m, M ≤ m → ∀ v : ℤ, P * fib m v ≤ Q * fib (m + 1) v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m _ ih =>
    intro v
    obtain ⟨w, hw⟩ := exists_w (m + 1) v
    have hw' : ∀ d : ℕ, d ∈ (Finset.Icc 1 9 : Finset ℕ) → (2 : ℤ) ∣ v - d →
        10 * w d ≡ v - d [ZMOD 2 ^ (m + 1)] := by
      intro d _ hd
      have h := hw d hd
      rw [pow_succ] at h
      exact h.of_mul_right 2
    rw [fib_succ (m + 1) v w (fun d _ hd => hw d hd), fib_succ m v w hw', Finset.mul_sum,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    split_ifs
    · exact ih (w d)
    · simp

/-! ### The kernel computation of `f_11` and `f_12` -/

/-- A complete binary trie, indexed by the bits of the key, least significant bit first. -/
inductive Trie
  | leaf (x : ℕ)
  | node (l r : Trie)

/-- Lookup in a trie. -/
def Trie.get : Trie → ℕ → ℕ
  | .leaf x, _ => x
  | .node l r, u => if u % 2 = 0 then l.get (u / 2) else r.get (u / 2)

/-- The trie of depth `m` holding `f 0, …, f (2^m - 1)`. -/
def Trie.build : ℕ → (ℕ → ℕ) → Trie
  | 0, f => .leaf (f 0)
  | m + 1, f => .node (build m fun u => f (2 * u)) (build m fun u => f (2 * u + 1))

lemma Trie.get_build : ∀ (m : ℕ) (f : ℕ → ℕ) (u : ℕ), u < 2 ^ m → (Trie.build m f).get u = f u
  | 0, f, u, hu => by
    have : u = 0 := by simpa using hu
    subst this
    rfl
  | m + 1, f, u, hu => by
    rw [pow_succ] at hu
    simp only [build, get]
    split_ifs with h
    · rw [get_build m _ (u / 2) (by omega)]
      congr 1
      omega
    · rw [get_build m _ (u / 2) (by omega)]
      congr 1
      omega

/-- The index `(u - d)/10 mod 2^m`, using `3277 · 5 = 1 + 2^14`. -/
def fibIdx (m u d : ℕ) : ℕ := (u + 2 ^ (m + 5) - d) / 2 * 3277 % 2 ^ m

/-- One term of the fibre recursion, read from a table of level `m`. -/
def fibTerm (m : ℕ) (t : Trie) (u d : ℕ) : ℕ :=
  if (u + d) % 2 = 0 then t.get (fibIdx m u d) else 0

/-- The table of level `m + 1` at `u`, from the table of level `m`. -/
def fibStep (m : ℕ) (t : Trie) (u : ℕ) : ℕ := ∑ d ∈ (Finset.Icc 1 9 : Finset ℕ), fibTerm m t u d

/-- The tables of `f_m` on `0, …, 2^m - 1`. -/
def fibTable : ℕ → Trie
  | 0 => .leaf 1
  | m + 1 => Trie.build (m + 1) (fibStep m (fibTable m))

lemma fib_zero_zero : fib 0 0 = 1 := by decide

lemma ten_mul_fibIdx_modEq {m u d : ℕ} (hm : m ≤ 13) (hd : d ≤ 9) (hud : (u + d) % 2 = 0) :
    10 * (((u + 2 ^ (m + 5) - d) / 2 * 3277 : ℕ) : ℤ) ≡ (u : ℤ) - d [ZMOD 2 ^ (m + 1)] := by
  have h32 : 32 ≤ 2 ^ (m + 5) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := m); omega
  obtain ⟨z, hz⟩ : ∃ z, u + 2 ^ (m + 5) - d = 2 * z := ⟨(u + 2 ^ (m + 5) - d) / 2, by
    have : (2 ^ (m + 5)) % 2 = 0 := by rw [pow_succ]; omega
    omega⟩
  have hz' : ((u + 2 ^ (m + 5) - d : ℕ) : ℤ) = (u : ℤ) + 2 ^ (m + 5) - d := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hz, Nat.mul_div_cancel_left z two_pos]
  have hzz : (2 : ℤ) * z = (u : ℤ) + 2 ^ (m + 5) - d := by rw [← hz', hz]; push_cast; ring
  rw [Int.modEq_iff_dvd]
  -- `u - d - 10 · 3277 z = -(2^(m+5) + 2^14 (u + 2^(m+5) - d))`
  have h14 : (2 : ℤ) ^ 14 = 2 ^ (m + 1) * 2 ^ (13 - m) := by
    rw [← pow_add]; congr 1; omega
  have hm5 : (2 : ℤ) ^ (m + 5) = 2 ^ (m + 1) * 2 ^ 4 := by rw [← pow_add]
  refine ⟨-(2 ^ 4 + 2 ^ (13 - m) * 2 * z), ?_⟩
  push_cast
  linear_combination (-1 : ℤ) * hzz + (-2 * (z : ℤ)) * h14 + (-1 : ℤ) * hm5

/-- The table of level `m ≤ 13` holds `f_m`. -/
lemma fibTable_get : ∀ m, m ≤ 13 → ∀ u, u < 2 ^ m → (fibTable m).get u = fib m u
  | 0, _, u, hu => by
    have : u = 0 := by simpa using hu
    subst this
    simp [fibTable, Trie.get, fib_zero_zero]
  | m + 1, hm, u, hu => by
    rw [fibTable, Trie.get_build _ _ _ hu, fibStep]
    rw [fib_succ m u (fun d => (((u + 2 ^ (m + 5) - d) / 2 * 3277 : ℕ) : ℤ))
      (fun d hd hdv => ten_mul_fibIdx_modEq (by omega) (Finset.mem_Icc.1 hd).2 (by omega))]
    apply Finset.sum_congr rfl
    intro d _
    unfold fibTerm
    by_cases h : (u + d) % 2 = 0
    · have h' : (2 : ℤ) ∣ (u : ℤ) - d := by omega
      rw [if_pos h, if_pos h', fibTable_get m (by omega) (fibIdx m u d)
        (by unfold fibIdx; exact Nat.mod_lt _ (by positivity))]
      apply fib_congr
      unfold fibIdx
      rw [Int.natCast_mod]
      push_cast
      exact Int.mod_modEq _ _
    · have h' : ¬ (2 : ℤ) ∣ (u : ℤ) - d := by omega
      rw [if_neg h, if_neg h']

/-- The kernel check behind Certificate 1. -/
def checkFib : Bool :=
  let t11 := fibTable 11
  let t12 := fibTable 12
  (List.range 4096).all fun u =>
    decide (13643749 * t12.get u ≤ 61396890 * t11.get (u % 2048)) &&
    decide (61396851 * t11.get (u % 2048) ≤ 13643749 * t12.get u) &&
    decide (1 ≤ t11.get (u % 2048))

theorem checkFib_eq_true : checkFib = true := by decide +kernel

/-- **Certificate 1**, in integers, for one residue. -/
lemma cert_fib (v : ℤ) :
    13643749 * fib 12 v ≤ 61396890 * fib 11 v ∧
    61396851 * fib 11 v ≤ 13643749 * fib 12 v ∧ 1 ≤ fib 11 v := by
  have hc := checkFib_eq_true
  unfold checkFib at hc
  rw [List.all_eq_true] at hc
  have hnn : 0 ≤ v % 4096 := Int.emod_nonneg v (by norm_num)
  set u := (v % 4096).toNat with hudef
  have hu' : (u : ℤ) = v % 4096 := Int.toNat_of_nonneg hnn
  have hu : u < 4096 := by omega
  have hc' := hc u (List.mem_range.2 hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  rw [fibTable_get 12 (by norm_num) u (by norm_num; omega),
    fibTable_get 11 (by norm_num) (u % 2048) (by norm_num; omega)] at hc'
  have h12 : fib 12 (u : ℤ) = fib 12 v := fib_congr (by unfold Int.ModEq; norm_num; omega)
  have h11 : fib 11 ((u % 2048 : ℕ) : ℤ) = fib 11 v :=
    fib_congr (by unfold Int.ModEq; push_cast; norm_num; omega)
  rw [h12, h11] at hc'
  exact ⟨hc'.1.1, hc'.1.2, hc'.2⟩

lemma fib_iter_upper (k : ℕ) (v : ℤ) :
    13643749 ^ k * fib (11 + k) v ≤ 61396890 ^ k * fib 11 v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have h1 := fib_ratio_upper (fun v => (cert_fib v).1) (11 + k) (by omega) v
    calc 13643749 ^ (k + 1) * fib (11 + (k + 1)) v
        = 13643749 ^ k * (13643749 * fib (11 + k + 1) v) := by rw [pow_succ]; ring_nf
      _ ≤ 13643749 ^ k * (61396890 * fib (11 + k) v) := Nat.mul_le_mul_left _ h1
      _ = 61396890 * (13643749 ^ k * fib (11 + k) v) := by ring
      _ ≤ 61396890 * (61396890 ^ k * fib 11 v) := Nat.mul_le_mul_left _ (ih v)
      _ = 61396890 ^ (k + 1) * fib 11 v := by rw [pow_succ]; ring

lemma fib_iter_lower (k : ℕ) (v : ℤ) :
    61396851 ^ k * fib 11 v ≤ 13643749 ^ k * fib (11 + k) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have h1 := fib_ratio_lower (fun v => (cert_fib v).2.1) (11 + k) (by omega) v
    calc 61396851 ^ (k + 1) * fib 11 v
        = 61396851 * (61396851 ^ k * fib 11 v) := by rw [pow_succ]; ring
      _ ≤ 61396851 * (13643749 ^ k * fib (11 + k) v) := Nat.mul_le_mul_left _ (ih v)
      _ = 13643749 ^ k * (61396851 * fib (11 + k) v) := by ring
      _ ≤ 13643749 ^ k * (13643749 * fib (11 + k + 1) v) := Nat.mul_le_mul_left _ h1
      _ = 13643749 ^ (k + 1) * fib (11 + (k + 1)) v := by rw [pow_succ]; ring_nf

/-- The constant `λ` of Certificate 1. -/
noncomputable def lam : ℝ := 61396890 / 13643749

/-- The constant `λ₋` of Certificate 1. -/
noncomputable def lamMinus : ℝ := 61396851 / 13643749

lemma one_le_lam : 1 ≤ lam := by unfold lam; norm_num

lemma lam_pos : 0 < lam := by unfold lam; norm_num

/-- **Upper bound from Certificate 1:** `f_m(v) ≤ 10^11 λ^m` for all `m` and `v`. -/
theorem fib_le (m : ℕ) (v : ℤ) : (fib m v : ℝ) ≤ 10 ^ 11 * lam ^ m := by
  rcases le_or_gt m 11 with hm | hm
  · have h1 : (fib m v : ℝ) ≤ 10 ^ m := by exact_mod_cast fib_le_ten_pow m v
    have h2 : (10 : ℝ) ^ m ≤ 10 ^ 11 := pow_le_pow_right₀ (by norm_num) hm
    have h3 : (1 : ℝ) ≤ lam ^ m := one_le_pow₀ one_le_lam
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = 11 + k := ⟨m - 11, by omega⟩
    have h := fib_iter_upper k v
    have h' : (13643749 : ℝ) ^ k * fib (11 + k) v ≤ 61396890 ^ k * fib 11 v := by
      exact_mod_cast h
    have h11 : (fib 11 v : ℝ) ≤ 10 ^ 11 := by exact_mod_cast fib_le_ten_pow 11 v
    have hQ : (0 : ℝ) < 13643749 ^ k := by positivity
    have hlam : lam ^ k = (61396890 : ℝ) ^ k / 13643749 ^ k := by rw [lam, div_pow]
    have hfib : (fib (11 + k) v : ℝ) ≤ lam ^ k * fib 11 v := by
      rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hQ]
      linarith
    have hpow : lam ^ k ≤ lam ^ (11 + k) := pow_le_pow_right₀ one_le_lam (by omega)
    have hk0 : (0 : ℝ) ≤ lam ^ k := pow_nonneg lam_pos.le k
    calc (fib (11 + k) v : ℝ) ≤ lam ^ k * fib 11 v := hfib
      _ ≤ lam ^ k * 10 ^ 11 := mul_le_mul_of_nonneg_left h11 hk0
      _ ≤ lam ^ (11 + k) * 10 ^ 11 :=
        mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
      _ = 10 ^ 11 * lam ^ (11 + k) := by ring

/-- **Lower bound from Certificate 1:** `f_m(v) ≥ λ₋^(m - 11)` for `m ≥ 11`. -/
theorem fib_ge (k : ℕ) (v : ℤ) : lamMinus ^ k ≤ (fib (11 + k) v : ℝ) := by
  have h := fib_iter_lower k v
  have h' : (61396851 : ℝ) ^ k * fib 11 v ≤ 13643749 ^ k * fib (11 + k) v := by
    exact_mod_cast h
  have h11 : (1 : ℝ) ≤ fib 11 v := by exact_mod_cast (cert_fib v).2.2
  have hQ : (0 : ℝ) < 13643749 ^ k := by positivity
  rw [lamMinus, div_pow, div_le_iff₀ hQ]
  have : (61396851 : ℝ) ^ k ≤ 61396851 ^ k * fib 11 v := le_mul_of_one_le_right (pow_nonneg (by norm_num) k) h11
  linarith

end ZeroFreePowers
