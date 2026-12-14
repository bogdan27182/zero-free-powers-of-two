import ZeroFreePowers.SumSplit
import ZeroFreePowers.Realization

/-!
# Discrete logarithms base 2 modulo `5^j`, and additive characters

Since `2` has order `P_j = 4 · 5^(j-1)` modulo `5^j` (Lemma 2.1), every unit modulo `5^j` is a
power of two. `dlog j y ∈ [0, P_j)` is its exponent. The characters of the paper are
`χ(y) = e(k · dlog j y / P_j)`.

* `dlog_mul`: `dlog(xy) ≡ dlog x + dlog y (mod P_j)`.
* `ex_dlog_one_add`: for `j = 2s` and `k = 5^d k'`, `e(k · dlog(1 + 5^s z)/P_j) = e(c z/5^(s-d))`
  with `c = k' ω̄`, where `2^(P_s) = 1 + 5^s ω`. This is the first step in the proof of
  Proposition 2.3.
* `sum_ex_orth`: `∑_{m<N} e(my/N) = N` if `N ∣ y` and `0` otherwise.
-/

namespace ZeroFreePowers

open Finset

lemma period_pos (j : ℕ) : 0 < period j := one_le_period j

/-- `2^a ≡ 2^b (mod 5^j)` exactly when `a ≡ b (mod P_j)`. -/
theorem two_pow_modEq_five_iff {j a b : ℕ} (hj : 1 ≤ j) :
    2 ^ a ≡ 2 ^ b [MOD 5 ^ j] ↔ a ≡ b [MOD period j] := by
  wlog hle : b ≤ a generalizing a b
  · rw [Nat.ModEq.comm, Nat.ModEq.comm (n := period j)]
    exact this (by omega)
  have hsplit : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
  have hcop : Nat.Coprime (5 ^ j) (2 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  rw [hsplit, Nat.ModEq.comm (n := period j), Nat.modEq_iff_dvd' hle,
    ← two_pow_modEq_one_iff hj]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hcop (by rw [mul_one]; exact h)
  · intro h
    simpa using h.mul_left (2 ^ b)

/-- A discrete logarithm of `y` base `2` modulo `5^j`, in `[0, P_j)`. -/
noncomputable def dlog (j y : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ ¬ 5 ∣ y then
    Classical.choose (exists_two_pow_modEq_five h.1 h.2) % period j
  else 0

lemma dlog_lt (j y : ℕ) : dlog j y < period j := by
  unfold dlog
  split_ifs
  · exact Nat.mod_lt _ (period_pos j)
  · exact period_pos j

lemma dlog_spec {j y : ℕ} (hj : 1 ≤ j) (hy : ¬ 5 ∣ y) : 2 ^ dlog j y ≡ y [MOD 5 ^ j] := by
  unfold dlog
  rw [dif_pos ⟨hj, hy⟩]
  have h := Classical.choose_spec (exists_two_pow_modEq_five hj hy)
  refine Nat.ModEq.trans ?_ h
  exact (two_pow_modEq_five_iff hj).2 (Nat.mod_modEq _ _)

/-- If `2^n ≡ y (mod 5^j)` then `dlog j y ≡ n (mod P_j)`. -/
lemma dlog_modEq {j y n : ℕ} (hj : 1 ≤ j) (h : 2 ^ n ≡ y [MOD 5 ^ j]) :
    dlog j y ≡ n [MOD period j] := by
  have hy : ¬ 5 ∣ y := by
    intro h5
    have h1 : 2 ^ n % 5 = y % 5 := h.of_dvd (dvd_pow_self 5 (by omega))
    have h2 : (2 : ℕ) ^ n % 5 ≠ 0 := by
      intro h0
      have : 5 ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
      omega
    omega
  exact (two_pow_modEq_five_iff hj).1 ((dlog_spec hj hy).trans h.symm)

lemma dlog_congr {j x y : ℕ} (hj : 1 ≤ j) (h : x ≡ y [MOD 5 ^ j]) : dlog j x = dlog j y := by
  by_cases hx : 5 ∣ x
  · have hy : 5 ∣ y := by
      have : x % 5 = y % 5 := h.of_dvd (dvd_pow_self 5 (by omega))
      omega
    unfold dlog
    rw [dif_neg (by tauto), dif_neg (by tauto)]
  · have h1 := dlog_modEq hj ((dlog_spec hj hx).trans h)
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt (dlog_lt _ _), Nat.mod_eq_of_lt (dlog_lt _ _), eq_comm] at h1

lemma dlog_mul {j x y : ℕ} (hj : 1 ≤ j) (hx : ¬ 5 ∣ x) (hy : ¬ 5 ∣ y) :
    dlog j (x * y) ≡ dlog j x + dlog j y [MOD period j] := by
  apply dlog_modEq hj
  rw [pow_add]
  exact (dlog_spec hj hx).mul (dlog_spec hj hy)

/-! ### Additive characters -/

lemma ex_natCast_mul (n : ℕ) (x : ℝ) : ex (n * x) = ex x ^ n := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ex_add, ih, pow_succ]

/-- `e(kn/P)` depends only on `n mod P`. -/
lemma ex_mul_div_modEq {k n n' P : ℕ} (hP : 0 < P) (h : n ≡ n' [MOD P]) :
    ex ((k * n : ℕ) / P) = ex ((k * n' : ℕ) / P) := by
  have h' : (n : ℤ) ≡ n' [ZMOD P] := Int.natCast_modEq_iff.2 h
  obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd.1 h')
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have : ((k * n : ℕ) : ℝ) / P = ((k * n' : ℕ) : ℝ) / P + ((-(k * q) : ℤ) : ℝ) := by
    have hq' : (n' : ℝ) - n = P * q := by exact_mod_cast hq
    push_cast
    field_simp
    linear_combination (-(k : ℝ)) * hq'
  rw [this, ex_add_intCast]

/-- `e(n/N)` depends only on `n mod N`. -/
lemma ex_div_mod {n N : ℕ} (hN : 0 < N) : ex ((n : ℝ) / N) = ex (((n % N : ℕ) : ℝ) / N) := by
  have := ex_mul_div_modEq (k := 1) hN (Nat.mod_modEq n N).symm
  simpa using this

lemma ex_eq_one_iff (x : ℝ) : ex x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((x : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- **Orthogonality.** `∑_{m<N} e(my/N) = N` if `N ∣ y` and `0` otherwise. -/
lemma sum_ex_orth {N : ℕ} (hN : 0 < N) (y : ℕ) :
    ∑ m ∈ range N, ex ((m * y : ℕ) / N) = if N ∣ y then (N : ℂ) else 0 := by
  have hterm : ∀ m : ℕ, ex ((m * y : ℕ) / N) = ex ((y : ℝ) / N) ^ m := by
    intro m
    rw [← ex_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have : ex (((N * q : ℕ) : ℝ) / N) = 1 := by
      rw [show ((N * q : ℕ) : ℝ) / N = ((q : ℕ) : ℝ) by
        push_cast; field_simp]
      exact ex_natCast q
    simp only [this, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : ex ((y : ℝ) / N) ≠ 1 := by
      rw [Ne, ex_eq_one_iff]
      rintro ⟨n, hn⟩
      apply hdvd
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have h1 : (y : ℝ) = N * n := by field_simp at hn; linarith
      have h2 : (y : ℤ) = N * n := by exact_mod_cast h1
      exact Int.natCast_dvd_natCast.1 ⟨n, h2⟩
    rw [geom_sum_eq hne, ← ex_natCast_mul]
    have : ex ((N : ℝ) * ((y : ℝ) / N)) = 1 := by
      rw [show (N : ℝ) * ((y : ℝ) / N) = ((y : ℕ) : ℝ) by
        field_simp]
      exact ex_natCast y
    rw [this, sub_self, zero_div]

/-! ### The character on `1 + 5^s z` -/

/-- `2^(P_s) - 1 = 5^s ω` with `5 ∤ ω`. -/
lemma exists_omega {s : ℕ} (hs : 1 ≤ s) : ∃ ω, 2 ^ period s = 1 + 5 ^ s * ω ∧ ¬ 5 ∣ ω := by
  have hv := padicValNat_period_sub_one hs
  have h1 : 1 ≤ 2 ^ period s := Nat.one_le_two_pow
  have hne : 2 ^ period s - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ period s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ period s := Nat.pow_le_pow_right (by norm_num) (one_le_period s)
    omega
  have hdvd : 5 ^ s ∣ 2 ^ period s - 1 := by
    have := @pow_padicValNat_dvd 5 (2 ^ period s - 1)
    rwa [hv] at this
  obtain ⟨ω, hω⟩ := hdvd
  refine ⟨ω, by omega, fun h5 => ?_⟩
  have : 5 ^ (s + 1) ∣ 2 ^ period s - 1 := by
    rw [hω, pow_succ]; exact Nat.mul_dvd_mul_left _ h5
  have := (padicValNat_dvd_iff_le hne).1 this
  omega

/-- `(1 + 5^s ω)^i ≡ 1 + 5^s i ω (mod 5^(2s))`. -/
lemma one_add_pow_modEq (s ω i : ℕ) :
    (1 + 5 ^ s * ω) ^ i ≡ 1 + 5 ^ s * (i * ω) [MOD 5 ^ (2 * s)] := by
  induction i with
  | zero => simp [Nat.ModEq.refl]
  | succ i ih =>
    rw [pow_succ]
    calc (1 + 5 ^ s * ω) ^ i * (1 + 5 ^ s * ω)
        ≡ (1 + 5 ^ s * (i * ω)) * (1 + 5 ^ s * ω) [MOD 5 ^ (2 * s)] := ih.mul_right _
      _ = 1 + 5 ^ s * ((i + 1) * ω) + 5 ^ (2 * s) * (i * ω * ω) := by
        rw [show 2 * s = s + s by ring, pow_add]; ring
      _ ≡ 1 + 5 ^ s * ((i + 1) * ω) [MOD 5 ^ (2 * s)] := by
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_left]

/-- `P_(2s) = 5^s P_s`. -/
lemma period_two_mul {s : ℕ} (hs : 1 ≤ s) : period (2 * s) = 5 ^ s * period s := by
  unfold period
  rw [show 2 * s - 1 = s + (s - 1) by omega, pow_add]
  ring

/-- **The character on `1 + 5^s z`.** For `j = 2s`, `k = 5^d k'` with `d + r = s`, and any `z`,
`e(k · dlog(1 + 5^s z)/P_j) = e(c z / 5^r)` where `c = k' ω̄`. -/
lemma ex_dlog_one_add {s d r k' ω ωb : ℕ} (hs : 1 ≤ s) (hdr : d + r = s)
    (hω : 2 ^ period s = 1 + 5 ^ s * ω) (hωb : ω * ωb ≡ 1 [MOD 5 ^ s]) (z : ℕ) :
    ex ((5 ^ d * k' * dlog (2 * s) (1 + 5 ^ s * z) : ℕ) / period (2 * s)) =
      ex ((k' * ωb * z : ℕ) / 5 ^ r) := by
  set i := z * ωb % 5 ^ s with hi
  have hiω : i * ω ≡ z [MOD 5 ^ s] := by
    calc i * ω ≡ z * ωb * ω [MOD 5 ^ s] := (Nat.mod_modEq _ _).mul_right _
      _ = z * (ω * ωb) := by ring
      _ ≡ z * 1 [MOD 5 ^ s] := hωb.mul_left _
      _ = z := mul_one z
  have h2s : 1 ≤ 2 * s := by omega
  -- `2^(P_s i) ≡ 1 + 5^s z (mod 5^(2s))`
  have hpow : 2 ^ (period s * i) ≡ 1 + 5 ^ s * z [MOD 5 ^ (2 * s)] := by
    rw [pow_mul (2 : ℕ) (period s) i, hω]
    refine (one_add_pow_modEq s ω i).trans ?_
    refine Nat.ModEq.add_left 1 ?_
    rw [show 2 * s = s + s by ring, pow_add]
    exact Nat.ModEq.mul_left' _ hiω
  have hdl := dlog_modEq h2s hpow
  rw [ex_mul_div_modEq (k := 5 ^ d * k') (period_pos _) hdl]
  -- `5^d k' P_s i / P_(2s) = k' i / 5^r`
  have hP : (period (2 * s) : ℝ) = 5 ^ d * 5 ^ r * period s := by
    rw [period_two_mul hs, ← hdr, pow_add]; push_cast; ring
  have hPs : (period s : ℝ) ≠ 0 := by exact_mod_cast (period_pos s).ne'
  have h1 : (((5 ^ d * k' * (period s * i) : ℕ) : ℝ) / period (2 * s)) =
      ((k' * i : ℕ) : ℝ) / 5 ^ r := by
    rw [hP]; push_cast; field_simp
  rw [h1]
  -- `i ≡ ωb z (mod 5^r)`
  have h3 : i ≡ ωb * z [MOD 5 ^ s] := by
    rw [hi, mul_comm z]; exact Nat.mod_modEq _ _
  have h4 := ex_mul_div_modEq (k := k') (pow_pos (by norm_num : 0 < 5) r)
    (h3.of_dvd (pow_dvd_pow 5 (by omega)))
  rw [show k' * ωb * z = k' * (ωb * z) by ring]
  simpa using h4

end ZeroFreePowers
