import ZeroFreePowers.Fibres
import ZeroFreePowers.Words

/-!
# Corollary 4.4: zero-free terms of `q · 2^(a + d t)`

For integers `q ≥ 1`, `a ≥ 0`, `d ≥ 1` and `X ≥ 1`, at most `C X^0.93454` of the integers
`q · 2^(a + d t)`, `0 ≤ t < X`, have no decimal zero, with an absolute constant `C`
(`count_progression_le`). The case `q = d = 1` bounds the number of zero-free powers of two
among any `X` consecutive exponents (`count_interval_le`).

Proof. Split the indices by `t mod 4`. In one class the exponents form a progression with
step `D = 4d`, and `ν₅(2^D - 1) = v = 1 + ν₅(d)`. For exponents at least `4(v + m)`, with
`5^m ≥ X`, the `m`-digit blocks above the last `v` digits are pairwise distinct and lie in one
residue class modulo `2^m`, so at most `max_v f_m(v) ≤ 10^11 λ^m` of them are zero-free
(Certificate 1). Fewer than `4m + 4` indices have smaller exponents. Finally
`λ ≤ 5^0.93454`, checked in integers as `λ^50000 ≤ 5^46727`.
-/

namespace ZeroFreePowers

section QProgression

variable {q D v m n : ℕ} (hq : Nat.Coprime q 5) (hD : 1 ≤ D) (h5 : 5 ∣ 2 ^ D - 1)
  (hv : padicValNat 5 (2 ^ D - 1) = v)
include hD h5 hv

/-- The last `v` digits of `q · 2^(n + sD)` do not depend on `s` (for `n ≥ v`). -/
lemma q_low_word_const (hn : v ≤ n) (s : ℕ) :
    q * 2 ^ (n + s * D) % 10 ^ v = q * 2 ^ n % 10 ^ v := by
  have h5' : q * 2 ^ (n + s * D) ≡ q * 2 ^ n [MOD 5 ^ v] :=
    (pow_prog_modEq_five hD h5 hv n s).mul_left q
  have h2 : q * 2 ^ (n + s * D) ≡ q * 2 ^ n [MOD 2 ^ v] := by
    have e1 : q * 2 ^ (n + s * D) ≡ 0 [MOD 2 ^ v] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) q)
    have e2 : q * 2 ^ n ≡ 0 [MOD 2 ^ v] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow 2 hn) q)
    exact e1.trans e2.symm
  have := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow v v (by norm_num))).1 ⟨h2, h5'⟩
  rwa [two_pow_mul_five_pow] at this

include hq in
/-- The residues of `q · 2^(n + sD)` modulo `10^(v+m)` are pairwise distinct for `s < 5^m`. -/
lemma q_residue_injective {s s' : ℕ} (hs : s < 5 ^ m) (hs' : s' < 5 ^ m)
    (h : q * 2 ^ (n + s * D) % 10 ^ (v + m) = q * 2 ^ (n + s' * D) % 10 ^ (v + m)) :
    s = s' := by
  wlog hle : s' ≤ s generalizing s s'
  · exact (this hs' hs h.symm (by omega)).symm
  by_contra hne
  have h10 : q * 2 ^ (n + s * D) ≡ q * 2 ^ (n + s' * D) [MOD 10 ^ (v + m)] := h
  rw [← two_pow_mul_five_pow] at h10
  have h5' := Nat.ModEq.of_mul_left _ h10
  have hsplit : q * 2 ^ (n + s * D) = q * 2 ^ (n + s' * D) * (2 ^ D) ^ (s - s') := by
    rw [mul_assoc, ← pow_mul, ← pow_add]; congr 2
    rw [Nat.mul_comm D, Nat.sub_mul]
    have : s' * D ≤ s * D := Nat.mul_le_mul_right D hle
    omega
  rw [hsplit] at h5'
  have hcop : Nat.Coprime (5 ^ (v + m)) (q * 2 ^ (n + s' * D)) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_left _ hq.symm) (Nat.Coprime.pow _ _ (by norm_num))
  have hg1 : (2 ^ D) ^ (s - s') ≡ 1 [MOD 5 ^ (v + m)] :=
    Nat.ModEq.cancel_left_of_coprime hcop (by rw [mul_one]; exact h5')
  have hdvd := (pow_modEq_one_iff (one_lt_two_pow_D hD) h5 hv).1 hg1
  have := Nat.le_of_dvd (by omega) hdvd
  omega

include hq in
/-- The blocks of `q · 2^(n + sD)` are pairwise distinct for `s < 5^m`. -/
lemma q_block_injective (hn : v + m ≤ n) {s s' : ℕ} (hs : s < 5 ^ m) (hs' : s' < 5 ^ m)
    (h : block v m (q * 2 ^ (n + s * D)) = block v m (q * 2 ^ (n + s' * D))) : s = s' := by
  apply q_residue_injective hq hD h5 hv hs hs'
  rw [mod_ten_pow_add, mod_ten_pow_add, h, q_low_word_const hD h5 hv (by omega),
    q_low_word_const hD h5 hv (by omega)]

/-- The blocks of `q · 2^(n + sD)` are congruent modulo `2^m`. -/
lemma q_block_modEq (hn : v + m ≤ n) (s : ℕ) :
    block v m (q * 2 ^ (n + s * D)) ≡ block v m (q * 2 ^ n) [MOD 2 ^ m] := by
  have hdiv : ∀ e, v + m ≤ e → q * 2 ^ e % 10 ^ (v + m) ≡ 0 [MOD 2 ^ (v + m)] := by
    intro e he
    have h2 : 2 ^ (v + m) ∣ 10 ^ (v + m) := pow_dvd_pow_of_dvd (by norm_num) _
    exact Nat.modEq_zero_iff_dvd.2
      ((Nat.dvd_mod_iff h2).2 (Dvd.dvd.mul_left (pow_dvd_pow 2 he) q))
  have h1 := hdiv _ (show v + m ≤ n + s * D by omega)
  have h0 := hdiv n hn
  rw [mod_ten_pow_add, q_low_word_const hD h5 hv (by omega)] at h1
  rw [mod_ten_pow_add] at h0
  have h2 := Nat.ModEq.add_left_cancel' _ (h1.trans h0.symm)
  rw [← two_pow_mul_five_pow, mul_assoc, mul_assoc, pow_add] at h2
  have h3 := Nat.ModEq.mul_left_cancel' (by positivity) h2
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by norm_num)) h3

end QProgression

/-- The `m` digits above the last `v` digits of a zero-free `x ≥ 10^(v+m)` are nonzero. -/
lemma zeroFreeWord_block {x v m : ℕ} (hx : NoZeroDigit x) (hlen : 10 ^ (v + m) ≤ x) :
    ZeroFreeWord m (block v m x) := by
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi h0 => ?_⟩
  unfold block at h0
  rw [digit_mod_pow hi, digit_div_pow] at h0
  exact not_noZeroDigit_of_digit h0
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlen) hx

/-- **Counting in `ℕ`.** If `X ≤ 5^m` and `f_m(β) ≤ F` for all `β`, then at most
`4m + 4 + 4F` of the integers `q · 2^(a + t d)`, `t < X`, are zero-free. -/
theorem count_progression_nat {q a d X m F : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hXm : X ≤ 5 ^ m)
    (hF : ∀ β : ℤ, fib m β ≤ F) :
    ((Finset.range X).filter fun t => NoZeroDigit (q * 2 ^ (a + t * d))).card ≤
      4 * m + 4 + 4 * F := by
  classical
  set S := (Finset.range X).filter fun t => NoZeroDigit (q * 2 ^ (a + t * d)) with hS
  by_cases h5q : 5 ∣ q
  · -- a units zero at every positive exponent
    have hsub : S ⊆ {0} := by
      intro t ht
      simp only [hS, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_singleton]
      by_contra ht0
      have hpos : 1 ≤ a + t * d := by
        have : 1 ≤ t * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ht0 (by omega))
        omega
      have h10 : 10 ∣ q * 2 ^ (a + t * d) := by
        obtain ⟨r, hr⟩ := h5q
        obtain ⟨e, he⟩ : ∃ e, a + t * d = e + 1 := ⟨a + t * d - 1, by omega⟩
        rw [hr, he, pow_succ]
        exact ⟨r * 2 ^ e, by ring⟩
      have hd0 : digit (q * 2 ^ (a + t * d)) 0 = 0 := by
        rw [digit_zero]; omega
      have hge : 10 ^ (0 + 1) ≤ q * 2 ^ (a + t * d) := by
        have := Nat.le_of_dvd (by positivity) h10
        simpa using this
      exact not_noZeroDigit_of_digit hd0 hge ht.2
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  have hq5 : Nat.Coprime q 5 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5q)
  set v := 1 + padicValNat 5 d with hvdef
  set D := 4 * d with hDdef
  have hD : 1 ≤ D := by omega
  have h5 : 5 ∣ 2 ^ D - 1 := five_dvd_two_pow_four_mul_sub_one d
  have hv : padicValNat 5 (2 ^ D - 1) = v := v_eq hd
  have hvd : v ≤ d := one_add_padicValNat_le hd
  -- small exponents
  set P : ℕ → Prop := fun t => a + t * d < 4 * (v + m) with hP
  have hsmall : (S.filter P).card ≤ 4 * m + 4 := by
    have hsub : S.filter P ⊆ Finset.range (4 * m + 4) := by
      intro t ht
      simp only [Finset.mem_filter, hP] at ht
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      have : (4 * m + 4) * d ≤ t * d := Nat.mul_le_mul_right d hge
      nlinarith
    simpa using Finset.card_le_card hsub
  -- one residue class of large exponents
  have hclass : ∀ c, ((S.filter fun t => ¬ P t).filter fun t => t % 4 = c).card ≤ F := by
    intro c
    set B := (S.filter fun t => ¬ P t).filter fun t => t % 4 = c with hB
    rcases B.eq_empty_or_nonempty with hE | hne
    · rw [hE]; simp
    set t0 := B.min' hne with ht0
    have ht0B : t0 ∈ B := Finset.min'_mem B hne
    have hmem : ∀ t ∈ B, t < X ∧ NoZeroDigit (q * 2 ^ (a + t * d)) ∧
        4 * (v + m) ≤ a + t * d ∧ t % 4 = c := by
      intro t ht
      simp only [hB, hS, Finset.mem_filter, Finset.mem_range, hP] at ht
      exact ⟨ht.1.1.1, ht.1.1.2, by omega, ht.2⟩
    obtain ⟨hX0, -, hbig0, hc0⟩ := hmem t0 ht0B
    set n := a + t0 * d with hndef
    have hn : v + m ≤ n := by omega
    -- every member is `t0 + 4k` with `k < 5^m`
    have hrep : ∀ t ∈ B, a + t * d = n + (t - t0) / 4 * D ∧ (t - t0) / 4 < 5 ^ m := by
      intro t ht
      have hle : t0 ≤ t := Finset.min'_le B t ht
      obtain ⟨hX, -, -, hc⟩ := hmem t ht
      have h4 : 4 ∣ t - t0 := by omega
      obtain ⟨k, hk⟩ := h4
      have hk' : (t - t0) / 4 = k := by omega
      refine ⟨?_, by omega⟩
      rw [hk', hndef, hDdef]
      have : t = t0 + 4 * k := by omega
      rw [this]; ring
    set β : ℤ := (block v m (q * 2 ^ n) : ℤ) with hβ
    set T := (Finset.range (10 ^ m)).filter fun b => ZeroFreeWord m b ∧ (b : ℤ) ≡ β [ZMOD 2 ^ m]
      with hT
    have hcard : B.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun t => block v m (q * 2 ^ (a + t * d)))
      · intro t ht
        obtain ⟨-, hz, hbig, -⟩ := hmem t ht
        obtain ⟨he, hk⟩ := hrep t ht
        simp only [hT, Finset.coe_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
        · apply zeroFreeWord_block hz
          calc 10 ^ (v + m) ≤ 2 ^ (a + t * d) := ten_pow_le_two_pow hbig
            _ ≤ q * 2 ^ (a + t * d) := Nat.le_mul_of_pos_left _ (by omega)
        · rw [hβ, show ((2 : ℤ) ^ m) = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl,
            Int.natCast_modEq_iff, he]
          have := q_block_modEq (q := q) hD h5 hv hn ((t - t0) / 4)
          exact_mod_cast this
      · intro t ht t' ht' heq
        simp only at heq
        obtain ⟨he, hk⟩ := hrep t ht
        obtain ⟨he', hk'⟩ := hrep t' ht'
        rw [he, he'] at heq
        have hkk := q_block_injective hq5 hD h5 hv hn hk hk' heq
        have hle : t0 ≤ t := Finset.min'_le B t ht
        have hle' : t0 ≤ t' := Finset.min'_le B t' ht'
        obtain ⟨-, -, -, hc⟩ := hmem t ht
        obtain ⟨-, -, -, hc'⟩ := hmem t' ht'
        omega
    calc B.card ≤ T.card := hcard
      _ = fib m β := rfl
      _ ≤ F := hF β
  have hlarge : (S.filter fun t => ¬ P t).card ≤ 4 * F := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t % 4) (t := Finset.range 4)]
    · calc ∑ c ∈ Finset.range 4, ((S.filter fun t => ¬ P t).filter fun t => t % 4 = c).card
          ≤ ∑ _c ∈ Finset.range 4, F := Finset.sum_le_sum fun c _ => hclass c
        _ = 4 * F := by simp
    · intro t _
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  omega

/-! ### The exponent `0.93454` -/

/-- `λ^50000 ≤ 5^46727`, in integers. -/
lemma lam_pow_check : 61396890 ^ 50000 ≤ 5 ^ 46727 * 13643749 ^ 50000 := by decide +kernel

/-- If `x^b ≤ 5^a` with `x ≥ 0` and `b > 0`, then `x ≤ 5^(a/b)`. -/
lemma le_rpow_of_pow_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hb : 0 < b) (h : x ^ b ≤ (5 : ℝ) ^ a) :
    x ≤ (5 : ℝ) ^ ((a : ℝ) / b) := by
  have h1 : x = (x ^ b) ^ ((b : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hb.ne').symm
  have h2 : (5 : ℝ) ^ ((a : ℝ) / b) = ((5 : ℝ) ^ a) ^ ((b : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_mul_inv]
  rw [h1, h2]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

/-- `λ ≤ 5^0.93454`. -/
lemma lam_le_rpow : lam ≤ (5 : ℝ) ^ (0.93454 : ℝ) := by
  have hpow : lam ^ 50000 ≤ (5 : ℝ) ^ 46727 := by
    rw [lam, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast lam_pow_check
  have h := le_rpow_of_pow_le lam_pos.le (by norm_num) hpow
  have he : ((46727 : ℕ) : ℝ) / ((50000 : ℕ) : ℝ) = (0.93454 : ℝ) := by norm_num
  rwa [he] at h

/-- If `λ ≤ 5^e`, `e ≥ 0` and `5^k ≤ X`, then `λ^k ≤ X^e`. -/
lemma pow_le_rpow_of_le {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hxe : x ≤ (5 : ℝ) ^ e) {k X : ℕ}
    (h : 5 ^ k ≤ X) : x ^ k ≤ (X : ℝ) ^ e := by
  calc x ^ k ≤ ((5 : ℝ) ^ e) ^ k := pow_le_pow_left₀ hx hxe k
    _ = ((5 : ℝ) ^ k) ^ e := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ e) k, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (X : ℝ) ^ e := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) he

/-- If `5^k ≤ X` then `λ^k ≤ X^0.93454`. -/
lemma lam_pow_le_rpow {k X : ℕ} (h : 5 ^ k ≤ X) : lam ^ k ≤ (X : ℝ) ^ (0.93454 : ℝ) :=
  pow_le_rpow_of_le lam_pos.le (by norm_num) lam_le_rpow h

/-- **Corollary 4.4.** There is an absolute constant `C` such that for all integers `q ≥ 1`,
`a ≥ 0`, `d ≥ 1` and `X`, at most `C X^0.93454` of the integers `q · 2^(a + d t)`, `0 ≤ t < X`,
have no decimal zero. -/
theorem count_progression_le : ∃ C : ℝ, ∀ q a d X : ℕ, 1 ≤ q → 1 ≤ d →
    (((Finset.range X).filter fun t => NoZeroDigit (q * 2 ^ (a + t * d))).card : ℝ) ≤
      C * (X : ℝ) ^ (0.93454 : ℝ) := by
  refine ⟨(4 * 10 ^ 11 + 4) * lam, fun q a d X hq hd => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [Real.zero_rpow (by norm_num : (0.93454 : ℝ) ≠ 0)]
  set k := Nat.log 5 X with hk
  have hXk : X ≤ 5 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by norm_num) X).le
  have hkX : 5 ^ k ≤ X := Nat.pow_log_le_self 5 (by omega)
  set m := k + 1 with hm
  set F := ⌊(10 : ℝ) ^ 11 * lam ^ m⌋₊ with hFdef
  have hF : ∀ β : ℤ, fib m β ≤ F := fun β => Nat.le_floor (fib_le m β)
  have hcount := count_progression_nat (a := a) hq hd hXk hF
  have hFle : (F : ℝ) ≤ 10 ^ 11 * lam ^ m :=
    Nat.floor_le (by have := lam_pos; positivity)
  have hm2 : ((m : ℕ) : ℝ) + 1 ≤ lam ^ m := by
    have h2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2' : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2
    have hl2 : (2 : ℝ) ≤ lam := by unfold lam; norm_num
    have : (2 : ℝ) ^ m ≤ lam ^ m := pow_le_pow_left₀ (by norm_num) hl2 m
    push_cast at h2'
    linarith
  have hlamk : lam ^ k ≤ (X : ℝ) ^ (0.93454 : ℝ) := lam_pow_le_rpow hkX
  have hlm : lam ^ m = lam * lam ^ k := by rw [hm, pow_succ]; ring
  have hcount' : (((Finset.range X).filter fun t => NoZeroDigit (q * 2 ^ (a + t * d))).card : ℝ)
      ≤ 4 * m + 4 + 4 * F := by exact_mod_cast hcount
  have hlam0 := lam_pos
  calc _ ≤ 4 * (m : ℝ) + 4 + 4 * F := hcount'
    _ ≤ 4 * lam ^ m + 4 * (10 ^ 11 * lam ^ m) := by linarith
    _ = (4 * 10 ^ 11 + 4) * lam * lam ^ k := by rw [hlm]; ring
    _ ≤ (4 * 10 ^ 11 + 4) * lam * (X : ℝ) ^ (0.93454 : ℝ) :=
        mul_le_mul_of_nonneg_left hlamk (by positivity)

/-- **Zero-free powers in an interval (Section 2.2).** Among any `X` consecutive exponents,
at most `C X^0.93454` powers of two have no decimal zero. -/
theorem count_interval_le : ∃ C : ℝ, ∀ a X : ℕ,
    (((Finset.range X).filter fun t => NoZeroDigit (2 ^ (a + t))).card : ℝ) ≤
      C * (X : ℝ) ^ (0.93454 : ℝ) := by
  obtain ⟨C, hC⟩ := count_progression_le
  refine ⟨C, fun a X => ?_⟩
  have := hC 1 a 1 X le_rfl le_rfl
  simpa using this

end ZeroFreePowers
