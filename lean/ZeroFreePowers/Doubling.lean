import ZeroFreePowers.Basic

/-!
# The structure of doubling (paper, Section 3)

Multiplying `x` by `M` (in the paper `M = 2^k`, the effect of `k` doublings) changes the
`j`-digit block `p` of `x` into the block `(M * p + c) % 10 ^ j`, where `c < M` is the carry
coming from the digits below the block. A block is *allowed* if some carry makes this output
zero-free, and *forbidden* otherwise.

This file proves Lemma 3.6 (runs of non-zero-free words) and the first two parts of
Theorem 3.3 (all words shorter than `r` are allowed, and the criterion for `r`-digit words),
where `r` is the least `j` with `M ≤ R_j`, equivalently the number of digits of `9 M`.
-/

namespace ZeroFreePowers

/-! ### Lemma 3.6: runs of words that contain a zero -/

/-- **Lemma 3.6.** A run of `L` consecutive `(j+1)`-digit words, all containing a zero and
all at least `R_{j+1}`, has length `L ≤ R_j`. (The run `[0, R_{j+1})` below the repunit is
the only longer one, by `not_zeroFreeWord_of_lt_repunit`.) -/
theorem run_length_le (j : ℕ) :
    ∀ a L : ℕ, repunit (j + 1) ≤ a → a + L ≤ 10 ^ (j + 1) →
      (∀ x, a ≤ x → x < a + L → ¬ ZeroFreeWord (j + 1) x) → L ≤ repunit j := by
  induction j with
  | zero =>
    intro a L ha haL hrun
    by_contra hL
    simp only [repunit, zero_add, pow_one] at ha haL hL
    apply hrun a le_rfl (by omega)
    rw [zeroFreeWord_succ, zeroFreeWord_zero_iff]
    omega
  | succ j ih =>
    intro a L ha haL hrun
    by_contra hL
    push Not at hL
    set T := 10 ^ (j + 1) with hT
    have hTpos : 0 < T := by positivity
    have h10T : 10 ^ (j + 1 + 1) = T * 10 := by rw [hT, pow_succ]
    have hRT : T ≤ repunit (j + 1 + 1) := by
      have := nine_mul_repunit (j + 1 + 1); omega
    have hRj : repunit j ≤ repunit (j + 1) := repunit_mono (by omega)
    -- the leading digit `e` of `a`
    set e := a / T with he
    have hdm := Nat.div_add_mod a T
    have hmodlt : a % T < T := Nat.mod_lt _ hTpos
    rw [← he] at hdm
    have he1 : 1 ≤ e := Nat.div_pos (hRT.trans ha) hTpos
    have he9 : e ≤ 9 := by
      have : a < 10 * T := by omega
      have : e < 10 := (Nat.div_lt_iff_lt_mul hTpos).2 (by omega)
      omega
    -- `e 99…9` is zero-free, so the run stays below it
    have hy : ZeroFreeWord (j + 1 + 1) (e * T + (T - 1)) :=
      (zeroFreeWord_lead he1 he9 (by omega)).2 (zeroFreeWord_nines _)
    have hTe : T * e = e * T := Nat.mul_comm _ _
    generalize hP : e * T = P at hTe hy
    rw [hTe] at hdm
    have hend : a + L ≤ P + (T - 1) := by
      by_contra h
      exact hrun _ (by omega) (by omega) hy
    -- the lower `j+1` digits form a run of non-zero-free words
    have hlow : ∀ z, a % T ≤ z → z < a % T + L → ¬ ZeroFreeWord (j + 1) z := by
      intro z hz1 hz2 hz
      have hzT : z < T := by omega
      have := (zeroFreeWord_lead (j := j + 1) he1 he9 hzT).2 hz
      rw [← hT, hP] at this
      exact hrun _ (by omega) (by omega) this
    by_cases hlo : repunit (j + 1) ≤ a % T
    · have := ih (a % T) L hlo (by omega) hlow
      omega
    · by_cases hin : repunit (j + 1) < a % T + L
      · exact hlow _ (by omega) hin (zeroFreeWord_repunit _)
      · omega

/-! ### Allowed and forbidden blocks -/

/-- A `j`-digit block `p` is *allowed* for the multiplier `M` if some incoming carry
`c < M` makes the output block `(M * p + c) % 10 ^ j` zero-free. -/
def Allowed (M j p : ℕ) : Prop := ∃ c < M, ZeroFreeWord j ((M * p + c) % 10 ^ j)

/-- A block is *forbidden* if it is not allowed. -/
def Forbidden (M j p : ℕ) : Prop := ¬ Allowed M j p

instance (M j p : ℕ) : Decidable (Allowed M j p) :=
  inferInstanceAs (Decidable (∃ c < M, ZeroFreeWord j ((M * p + c) % 10 ^ j)))

instance (M j p : ℕ) : Decidable (Forbidden M j p) :=
  inferInstanceAs (Decidable (¬ Allowed M j p))

/-- A `(j+1)`-digit word is *minimal forbidden* if it is forbidden while the `j`-digit words
obtained by deleting its leading digit or its units digit are both allowed. -/
def MinimalForbidden (M j p : ℕ) : Prop :=
  Forbidden M (j + 1) p ∧ Allowed M j (p % 10 ^ j) ∧ Allowed M j (p / 10)

/-- Allowedness only depends on the start `M * p % 10 ^ j` of the output interval. -/
lemma allowed_iff_start (M j p : ℕ) :
    Allowed M j p ↔ ∃ c < M, ZeroFreeWord j ((M * p % 10 ^ j + c) % 10 ^ j) := by
  simp only [Allowed, Nat.mod_add_mod]

/-- Core argument behind Theorem 3.3: if the output interval of `p` does not lie inside
`[0, R_j)`, and `M` exceeds the length `R_{j-1}` of the other runs, then `p` is allowed. -/
lemma allowed_of_not_low {M j p : ℕ} (hM : repunit (j - 1) < M)
    (hstart : repunit j < M * p % 10 ^ j + M) : Allowed M j p := by
  rw [allowed_iff_start]
  set T := 10 ^ j with hT
  set B := M * p % T with hB
  have hTpos : 0 < T := by positivity
  have hBT : B < T := Nat.mod_lt _ hTpos
  by_contra hA
  push Not at hA
  -- an output `x` of the interval that does not wrap is not zero-free
  have hrun : ∀ x, B ≤ x → x < B + M → x < T → ¬ ZeroFreeWord j x := by
    intro x h1 h2 h3 hx
    apply hA (x - B) (by omega)
    rwa [show B + (x - B) = x by omega, Nat.mod_eq_of_lt h3]
  -- if the interval reaches `T - 1 = 99…9`, that output is zero-free
  by_cases hwrap : T - 1 < B + M
  · exact hrun (T - 1) (by omega) hwrap (by omega) (zeroFreeWord_nines j)
  · -- otherwise the interval lies in `[0, T)`
    by_cases hlow : B ≤ repunit j
    · exact hrun (repunit j) hlow hstart (repunit_lt j) (zeroFreeWord_repunit j)
    · -- the interval is a run above `R_j`, so `M ≤ R_{j-1}` by Lemma 3.6
      cases j with
      | zero => simp [hT] at hBT; omega
      | succ j =>
        have := run_length_le j B M (by omega) (by omega)
          (fun x h1 h2 => hrun x h1 h2 (by omega))
        simp at hM
        omega

/-- **Theorem 3.3, words shorter than `r`.** If `R_j < M`, every `j`-digit word is allowed. -/
theorem allowed_of_repunit_lt {M j : ℕ} (hM : repunit j < M) (p : ℕ) : Allowed M j p :=
  allowed_of_not_low ((repunit_mono (Nat.sub_le j 1)).trans_lt hM) (by omega)

/-- **Theorem 3.3, words of length `r`.** If `R_{j} < M ≤ R_{j+1}`, a `(j+1)`-digit word `A`
is forbidden exactly when its output interval `[B, B + M)`, `B = M A mod 10^{j+1}`, lies below
the repunit `R_{j+1}`, that is, when `B ≤ u := R_{j+1} - M`. -/
theorem forbidden_iff_of_repunit {M j : ℕ} (h1 : repunit j < M) (h2 : M ≤ repunit (j + 1))
    (A : ℕ) : Forbidden M (j + 1) A ↔ M * A % 10 ^ (j + 1) ≤ repunit (j + 1) - M := by
  constructor
  · intro hF
    by_contra h
    exact hF (allowed_of_not_low (by simpa using h1) (by omega))
  · intro h ⟨c, hc, hz⟩
    have hB := Nat.mod_lt (M * A) (show 0 < 10 ^ (j + 1) by positivity)
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by have := repunit_lt (j + 1); omega)] at hz
    exact not_zeroFreeWord_of_lt_repunit (by omega) hz

/-! ### The width `r` -/

lemma exists_le_repunit (M : ℕ) : ∃ j, M ≤ repunit j := ⟨M, le_repunit_self M⟩

/-- `r(M)`: the least `j` with `M ≤ R_j`. -/
def rIndex (M : ℕ) : ℕ := Nat.find (exists_le_repunit M)

lemma le_repunit_rIndex (M : ℕ) : M ≤ repunit (rIndex M) := Nat.find_spec (exists_le_repunit M)

lemma repunit_lt_of_lt_rIndex {M j : ℕ} (h : j < rIndex M) : repunit j < M :=
  not_le.1 (Nat.find_min (exists_le_repunit M) h)

lemma rIndex_pos {M : ℕ} (hM : 1 ≤ M) : 1 ≤ rIndex M := by
  by_contra h
  have h0 : rIndex M = 0 := by omega
  have := le_repunit_rIndex M
  rw [h0] at this
  simp [repunit] at this
  omega

/-- `r(M)` is the number of decimal digits of `9 M`. -/
theorem rIndex_eq_digits_length (M : ℕ) : rIndex M = (Nat.digits 10 (9 * M)).length := by
  apply le_antisymm
  · apply Nat.find_min'
    rw [le_repunit_iff]
    exact (Nat.digits_length_le_iff (by norm_num) (9 * M)).1 le_rfl
  · rw [Nat.digits_length_le_iff (by norm_num), ← le_repunit_iff]
    exact le_repunit_rIndex M

/-- **Theorem 3.3 (first part).** Every word with fewer than `r` digits is allowed. -/
theorem allowed_of_lt_rIndex {M j : ℕ} (hj : j < rIndex M) (p : ℕ) : Allowed M j p :=
  allowed_of_repunit_lt (repunit_lt_of_lt_rIndex hj) p

/-- **Theorem 3.3 (second part).** An `r`-digit word `A` is forbidden if and only if
`M A mod 10^r ≤ R_r - M`. -/
theorem forbidden_rIndex_iff {M : ℕ} (hM : 1 ≤ M) (A : ℕ) :
    Forbidden M (rIndex M) A ↔ M * A % 10 ^ rIndex M ≤ repunit (rIndex M) - M := by
  obtain ⟨j, hj⟩ : ∃ j, rIndex M = j + 1 := ⟨rIndex M - 1, by have := rIndex_pos hM; omega⟩
  have h1 : repunit j < M := repunit_lt_of_lt_rIndex (by omega)
  have h2 : M ≤ repunit (j + 1) := hj ▸ le_repunit_rIndex M
  rw [hj]
  exact forbidden_iff_of_repunit h1 h2 A

end ZeroFreePowers
