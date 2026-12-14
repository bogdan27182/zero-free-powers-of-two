import ZeroFreePowers.Sec6Thm65

/-!
# Corollary 6.6: moments of the zero count in the remote window

`Ycen J n` is the number of zeros of `2^n` in positions `J, …, 2J - 1` minus `J/10`, and
`binMom J m` is the `m`-th moment of the same quantity for `J` independent uniform decimal digits,
that is, the `m`-th central moment of `Bin(J, 1/10)`.

* `cor_6_6`: for each fixed `m`, the class average of `Ycen^m` differs from `binMom J m` by
  `O(J^m exp(-c U))`.
* `binMom_four`: `binMom J 4 = 3 J² p² q² + J p q (1 - 6 p q)` with `p = 1/10`, `q = 9/10`.
* `cor_6_6_fourth`: the class average of `Ycen^4` is this value up to any fixed `δ > 0` for large `X`.
-/

namespace ZeroFreePowers

open Finset

/-- The centred indicator of the digit zero. -/
noncomputable def gz (x : ℕ) : ℝ := if x = 0 then 9 / 10 else -(1 / 10)

lemma abs_gz_le (x : ℕ) : |gz x| ≤ 1 := by
  unfold gz
  split_ifs <;> rw [abs_le] <;> constructor <;> norm_num

/-- The number of zeros of `2^n` in positions `J, …, 2J - 1`, minus `J/10`. -/
noncomputable def Ycen (J n : ℕ) : ℝ := ∑ s : Fin J, gz (digit (2 ^ n) (J + s))

/-- The `m`-th moment of the same quantity for `J` independent uniform decimal digits. -/
noncomputable def binMom (J m : ℕ) : ℝ :=
  (1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), (∑ s, gz (w s)) ^ m

lemma abs_prod_gz_le {m : ℕ} (f : Fin m → ℕ) : |∏ j, gz (f j)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => abs_gz_le _)

/-- A bounded function of the digits at `r` positions, against the total variation sum. -/
lemma tv_bound {r : ℕ} (p : Fin r → ℕ) (C : Finset ℕ) (F : (Fin r → ℕ) → ℝ)
    (hF : ∀ c ∈ Fintype.piFinset (fun _ : Fin r => range 10), |F c| ≤ 1) :
    |∑ n ∈ C, F (fun i => digit (2 ^ n) (p i)) -
        (C.card / 10 ^ r : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10), F c| ≤
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ r| := by
  classical
  have hmaps : ∀ n ∈ C, (fun i => digit (2 ^ n) (p i)) ∈
      Fintype.piFinset (fun _ : Fin r => range 10) := by
    intro n _
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
  have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun n => F (fun i => digit (2 ^ n) (p i)))
  have h2 : ∑ n ∈ C, F (fun i => digit (2 ^ n) (p i)) =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        ((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) * F c := by
    rw [← h1]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_congr rfl (g := fun _ => F c) (by
      intro n hn
      rw [(Finset.mem_filter.1 hn).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hfc : C.filter (fun n => (fun i => digit (2 ^ n) (p i)) = c) =
        C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i) :=
      Finset.filter_congr (fun n _ => ⟨fun h i => congrFun h i, fun h => funext h⟩)
    rw [hfc]
  rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF c hc)

/-- The product formula for independent digits. -/
lemma sum_prod_gz {K m : ℕ} (ν : Fin m → Fin K) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin K => range 10), ∏ j, gz (w (ν j)) =
      ∏ s : Fin K, ∑ x ∈ range 10, gz x ^ (univ.filter (fun j => ν j = s)).card := by
  classical
  have h : ∀ w : Fin K → ℕ, ∏ j, gz (w (ν j)) =
      ∏ s : Fin K, gz (w s) ^ (univ.filter (fun j => ν j = s)).card := by
    intro w
    rw [← Finset.prod_fiberwise univ ν (fun j => gz (w (ν j)))]
    apply Finset.prod_congr rfl
    intro s _
    rw [Finset.prod_congr rfl (g := fun _ => gz (w s)) (by
      intro j hj
      rw [(Finset.mem_filter.1 hj).2]), Finset.prod_const]
  simp_rw [h]
  rw [Finset.prod_univ_sum]

section tuple

variable {J m : ℕ} (τ : Fin m → Fin J)

/-- The number of distinct positions in a tuple. -/
noncomputable def tupR : ℕ := (univ.image τ).card

/-- The index of each entry of the tuple among its distinct positions. -/
noncomputable def tupIdx (j : Fin m) : Fin (tupR τ) :=
  (univ.image τ).equivFin ⟨τ j, Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩

/-- The distinct positions. -/
noncomputable def tupPos (i : Fin (tupR τ)) : Fin J := ((univ.image τ).equivFin.symm i : Fin J)

lemma tupPos_tupIdx (j : Fin m) : tupPos τ (tupIdx τ j) = τ j := by
  unfold tupPos tupIdx
  rw [Equiv.symm_apply_apply]

lemma tupPos_injective : Function.Injective (tupPos τ) := by
  intro i i' h
  unfold tupPos at h
  exact (univ.image τ).equivFin.symm.injective (Subtype.ext h)

lemma tupIdx_eq_iff (j : Fin m) (i : Fin (tupR τ)) : tupIdx τ j = i ↔ τ j = tupPos τ i := by
  constructor
  · rintro rfl
    exact (tupPos_tupIdx τ j).symm
  · intro h
    apply tupPos_injective τ
    rw [tupPos_tupIdx, h]

lemma tupR_le : tupR τ ≤ m := by
  unfold tupR
  simpa using Finset.card_image_le (s := (univ : Finset (Fin m))) (f := τ)

lemma image_tupPos : univ.image (tupPos τ) = univ.image τ := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have := ((univ.image τ).equivFin.symm i).property
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
    exact this
  · rintro ⟨j, rfl⟩
    exact ⟨tupIdx τ j, tupPos_tupIdx τ j⟩

/-- **The uniform model only sees the distinct positions.** -/
lemma unif_tuple :
    (1 / 10 ^ J : ℝ) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), ∏ j, gz (w (τ j)) =
      (1 / 10 ^ tupR τ : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin (tupR τ) => range 10),
        ∏ j, gz (c (tupIdx τ j)) := by
  classical
  set f : Fin J → ℝ := fun s =>
    (1 / 10) * ∑ x ∈ range 10, gz x ^ (univ.filter (fun j => τ j = s)).card with hf
  have h1 : (1 / 10 ^ J : ℝ) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
      ∏ j, gz (w (τ j)) = ∏ s, f s := by
    rw [sum_prod_gz, hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_div_pow]
  have h2 : (1 / 10 ^ tupR τ : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin (tupR τ) => range 10),
      ∏ j, gz (c (tupIdx τ j)) = ∏ i, f (tupPos τ i) := by
    rw [sum_prod_gz]
    have e : ∀ i, f (tupPos τ i) =
        (1 / 10) * ∑ x ∈ range 10, gz x ^ (univ.filter (fun j => tupIdx τ j = i)).card := by
      intro i
      simp only [hf]
      rw [Finset.filter_congr (fun j _ => (tupIdx_eq_iff τ j i).symm)]
    simp_rw [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div_pow]
  rw [h1, h2]
  have h3 : ∏ s, f s = ∏ s ∈ univ.image τ, f s := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun s _ hs => ?_)).symm
    have he : univ.filter (fun j => τ j = s) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro j _ h
      exact hs (h ▸ Finset.mem_image_of_mem τ (Finset.mem_univ j))
    simp only [hf, he, Finset.card_empty, pow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    norm_num
  rw [h3, ← image_tupPos τ, Finset.prod_image (fun i _ i' _ h => tupPos_injective τ h)]

/-- **The comparison for one tuple of positions.** -/
lemma tuple_compare (C : Finset ℕ) {B : ℝ}
    (h65 : ∀ r : ℕ, r ≤ m → ∀ p : Fin r → ℕ, Function.Injective p →
      (∀ i, J ≤ p i ∧ p i < 2 * J) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ r| ≤ B) :
    |∑ n ∈ C, ∏ j, gz (digit (2 ^ n) (J + τ j)) -
        C.card * ((1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
          ∏ j, gz (w (τ j)))| ≤ B := by
  have hpinj : Function.Injective (fun i => J + (tupPos τ i : ℕ)) := by
    intro i i' h
    simp only at h
    exact tupPos_injective τ (Fin.ext (by omega))
  have hpw : ∀ i, J ≤ J + (tupPos τ i : ℕ) ∧ J + (tupPos τ i : ℕ) < 2 * J := by
    intro i
    have := (tupPos τ i).isLt
    omega
  have hB := h65 (tupR τ) (tupR_le τ) _ hpinj hpw
  have htv := tv_bound (fun i => J + (tupPos τ i : ℕ)) C
    (fun c => ∏ j, gz (c (tupIdx τ j))) (fun c _ => abs_prod_gz_le _)
  have hcl : ∑ n ∈ C, ∏ j, gz (digit (2 ^ n) (J + τ j)) =
      ∑ n ∈ C, (fun c : Fin (tupR τ) → ℕ => ∏ j, gz (c (tupIdx τ j)))
        (fun i => digit (2 ^ n) (J + (tupPos τ i : ℕ))) := by
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro j _
    simp only [tupPos_tupIdx]
  have key : ∑ n ∈ C, ∏ j, gz (digit (2 ^ n) (J + τ j)) -
      C.card * ((1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
        ∏ j, gz (w (τ j))) =
      ∑ n ∈ C, (fun c : Fin (tupR τ) → ℕ => ∏ j, gz (c (tupIdx τ j)))
        (fun i => digit (2 ^ n) (J + (tupPos τ i : ℕ))) -
      (C.card / 10 ^ tupR τ : ℝ) * ∑ c ∈ Fintype.piFinset (fun _ : Fin (tupR τ) => range 10),
        ∏ j, gz (c (tupIdx τ j)) := by
    rw [hcl, unif_tuple τ]
    ring
  rw [key]
  exact htv.trans hB

end tuple

/-- The `m`-th power of a sum over `Fin J` as a sum over tuples. -/
lemma pow_sum_eq_tuples {J m : ℕ} (a : Fin J → ℝ) :
    (∑ s, a s) ^ m = ∑ τ : Fin m → Fin J, ∏ j, a (τ j) := by
  have e : (∑ s, a s) ^ m = ∏ _j : Fin m, ∑ s, a s := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **Moments against the independent model**, for any family of total variation bounds. -/
lemma moment_compare {J m : ℕ} (C : Finset ℕ) {B : ℝ}
    (h65 : ∀ r : ℕ, r ≤ m → ∀ p : Fin r → ℕ, Function.Injective p →
      (∀ i, J ≤ p i ∧ p i < 2 * J) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => range 10),
        |((C.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i)).card : ℝ) - C.card / 10 ^ r| ≤ B) :
    |∑ n ∈ C, Ycen J n ^ m - C.card * binMom J m| ≤ (J : ℝ) ^ m * B := by
  have hY : ∀ n, Ycen J n ^ m = ∑ τ : Fin m → Fin J, ∏ j, gz (digit (2 ^ n) (J + τ j)) :=
    fun n => pow_sum_eq_tuples _
  have hB : binMom J m = ∑ τ : Fin m → Fin J,
      (1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), ∏ j, gz (w (τ j)) := by
    unfold binMom
    have hw : ∀ w : Fin J → ℕ, (∑ s, gz (w s)) ^ m = ∑ τ : Fin m → Fin J, ∏ j, gz (w (τ j)) :=
      fun w => pow_sum_eq_tuples _
    simp_rw [hw]
    rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [hY]
  rw [hB, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ τ : Fin m → Fin J, |∑ n ∈ C, ∏ j, gz (digit (2 ^ n) (J + τ j)) -
        C.card * ((1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
          ∏ j, gz (w (τ j)))|
      ≤ ∑ _τ : Fin m → Fin J, B := Finset.sum_le_sum fun τ _ => tuple_compare τ C h65
    _ = (J : ℝ) ^ m * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

set_option maxHeartbeats 1000000 in
/-- **Corollary 6.6**, the moment comparison, from Lemma 6.4. -/
theorem cor_6_6 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      |∑ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X)),
          Ycen ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ n ^ m -
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card *
          binMom ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ m| ≤
      C * (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ m * Real.exp (-(c * L5 X ^ (2 * ε))) *
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨c₃, c₄, C, hc₃, hc₄, X₁, h65⟩ := thm_6_5 hκ0 hκ1 h64 hε0 hε1
  set Lt : ℝ := max 1 ((m / (c₃ * ε)) ^ (1 / ε)) with hLt
  refine ⟨c₄, C, hc₄, max X₁ ⌈(5 : ℝ) ^ Lt⌉₊, fun X hX N₀ a => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ Lt ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hL1 : 1 ≤ L5 X := le_trans (le_max_left _ _) hLt
  -- `m log L ≤ c₃ L^(2ε)`
  have hmlog : (m : ℝ) * Real.log (L5 X) ≤ c₃ * L5 X ^ (2 * ε) := by
    have hlog := Real.log_le_rpow_div (x := L5 X) (by linarith) hε0
    have hpow : (m / (c₃ * ε)) ≤ L5 X ^ ε := by
      have h1 : (m / (c₃ * ε)) ^ (1 / ε) ≤ L5 X := le_trans (le_max_right _ _) hLt
      exact le_rpow_of_rpow_inv_le hε0 (by positivity) h1
    have hsq : L5 X ^ (2 * ε) = L5 X ^ ε * L5 X ^ ε := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    have hLe0 : 0 ≤ L5 X ^ ε := by positivity
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * Real.log (L5 X) ≤ m * (L5 X ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hm0
      _ = (m / (c₃ * ε)) * (c₃ * L5 X ^ ε) := by field_simp
      _ ≤ L5 X ^ ε * (c₃ * L5 X ^ ε) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = c₃ * L5 X ^ (2 * ε) := by rw [hsq]; ring
  have hlog0 : 0 ≤ Real.log (L5 X) := Real.log_nonneg hL1
  set Cl := (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))
    with hCl
  have hbound := moment_compare (J := ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊) (m := m) Cl
    (B := C * Real.exp (-(c₄ * L5 X ^ (2 * ε))) * Cl.card) (by
      intro r hr p hpinj hp
      have hrlog : (r : ℝ) * Real.log (L5 X) ≤ c₃ * L5 X ^ (2 * ε) := by
        have : (r : ℝ) ≤ m := by exact_mod_cast hr
        nlinarith
      have h := h65 X hX1 N₀ a r hrlog p hpinj hp
      have e : ∀ c : Fin r → ℕ, (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) =
          a % period (kOf κ X) ∧ ∀ i, digit (2 ^ n) (p i) = c i) =
          Cl.filter (fun n => ∀ i, digit (2 ^ n) (p i) = c i) := by
        intro c
        rw [hCl, Finset.filter_filter]
      simp_rw [e] at h
      exact h)
  calc _ ≤ _ := hbound
    _ = _ := by ring

/-- The moments of the independent model satisfy the binomial recursion. -/
lemma binMom_succ (J k : ℕ) :
    binMom (J + 1) k = ∑ i ∈ range (k + 1),
      (k.choose i : ℝ) * ((1 / 10) * ∑ x ∈ range 10, gz x ^ i) * binMom J (k - i) := by
  unfold binMom
  have hpi : Fintype.piFinset (fun _ : Fin (J + 1) => range 10) =
      (range 10 ×ˢ Fintype.piFinset (fun _ : Fin J => range 10)).map
        (Fin.consEquiv (fun _ : Fin (J + 1) => ℕ)).toEmbedding := by
    have := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (J + 1) => range 10)
      (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    exact this
  rw [hpi, Finset.sum_map, Finset.sum_product]
  have hcons : ∀ (x : ℕ) (w : Fin J → ℕ),
      (∑ s, gz (((Fin.consEquiv (fun _ : Fin (J + 1) => ℕ)).toEmbedding (x, w)) s)) =
        gz x + ∑ s, gz (w s) := by
    intro x w
    rw [Fin.sum_univ_succ]
    rfl
  simp_rw [hcons, add_pow]
  have hR : ∀ i ∈ range (k + 1), (k.choose i : ℝ) * ((1 / 10) * ∑ x ∈ range 10, gz x ^ i) *
      ((1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
        (∑ s, gz (w s)) ^ (k - i)) =
      ∑ x ∈ range 10, ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
        1 / 10 ^ (J + 1) * (gz x ^ i * (∑ s, gz (w s)) ^ (k - i) * (k.choose i : ℝ)) := by
    intro i _
    rw [show (k.choose i : ℝ) * ((1 / 10) * ∑ x ∈ range 10, gz x ^ i) *
        ((1 / 10 ^ J) * ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10),
          (∑ s, gz (w s)) ^ (k - i)) =
        (1 / 10 ^ (J + 1) * (k.choose i : ℝ)) * ((∑ x ∈ range 10, gz x ^ i) *
          ∑ w ∈ Fintype.piFinset (fun _ : Fin J => range 10), (∑ s, gz (w s)) ^ (k - i)) by
      rw [pow_succ]; ring]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [Finset.sum_congr rfl hR]
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]

lemma sum_gz_pow (i : ℕ) :
    ∑ x ∈ range 10, gz x ^ i = (9 / 10 : ℝ) ^ i + 9 * (-(1 / 10 : ℝ)) ^ i := by
  simp [Finset.sum_range_succ, gz]
  ring

/-- **The fourth central moment of `Bin(J, 1/10)`.** -/
lemma binMom_four (J : ℕ) :
    binMom J 4 = 3 * (J : ℝ) ^ 2 * (1 / 10) ^ 2 * (9 / 10) ^ 2 +
      J * (1 / 10) * (9 / 10) * (1 - 6 * (1 / 10) * (9 / 10)) := by
  have h0 : ∀ J, binMom J 0 = 1 := by
    intro J
    unfold binMom
    simp only [pow_zero, Finset.sum_const, Fintype.card_piFinset, Finset.card_range,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  have h1 : ∀ J, binMom J 1 = 0 := by
    intro J
    induction J with
    | zero => simp [binMom]
    | succ J ih =>
        rw [binMom_succ]
        simp only [sum_gz_pow]
        simp [Finset.sum_range_succ, ih, h0]
        norm_num
  have h2 : ∀ J, binMom J 2 = (9 / 100) * J := by
    intro J
    induction J with
    | zero => simp [binMom]
    | succ J ih =>
        rw [binMom_succ]
        simp only [sum_gz_pow]
        simp [Finset.sum_range_succ, ih, h0, h1]

        ring
  have h3 : ∀ J, binMom J 3 = (72 / 1000) * J := by
    intro J
    induction J with
    | zero => simp [binMom]
    | succ J ih =>
        rw [binMom_succ]
        simp only [sum_gz_pow]
        simp [Finset.sum_range_succ, ih, h0, h1, h2, Nat.choose]

        ring
  induction J with
  | zero => simp [binMom]
  | succ J ih =>
      rw [binMom_succ]
      simp only [sum_gz_pow]
      simp [Finset.sum_range_succ, ih, h0, h1, h2, h3, Nat.choose]

      ring

/-- `L^6 exp(-c L^(2ε)) ≤ K exp(-(c/2) L^(2ε))`. -/
lemma pow6_mul_exp_le {L c ε : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hε : 0 < ε) :
    L ^ 6 * Real.exp (-(c * L ^ (2 * ε))) ≤
      (2 / c) ^ ⌈3 / (4 * (ε / 4))⌉₊ * (⌈3 / (4 * (ε / 4))⌉₊).factorial *
        Real.exp (-(c / 2 * L ^ (2 * ε))) := by
  have h := pow_mul_exp_le (L := L ^ 4) (c := c) (ε := ε / 4) (one_le_pow₀ hL) hc (by positivity)
  have hL0 : 0 ≤ L := by linarith
  have e1 : (L ^ 4) ^ ((3 : ℝ) / 2) = L ^ 6 := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL0, ← Real.rpow_natCast L 6]
    norm_num
  have e2 : (L ^ 4) ^ (2 * (ε / 4)) = L ^ (2 * ε) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  rw [e1, e2] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Corollary 6.6**, the fourth moment: `E[(Y - Jp)^4] = 3J²p²q² + Jpq(1 - 6pq) + o(1)`. -/
theorem cor_6_6_fourth {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (h64 : Lemma64 κ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ N₀ a : ℕ,
      |∑ n ∈ (Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X)),
          Ycen ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ n ^ 4 -
        ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card *
          (3 * (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ 2 * (1 / 10) ^ 2 * (9 / 10) ^ 2 +
            ⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ * (1 / 10) * (9 / 10) * (1 - 6 * (1 / 10) * (9 / 10)))| ≤
      δ * ((Ico N₀ (N₀ + X)).filter (fun n => n % period (kOf κ X) = a % period (kOf κ X))).card := by
  obtain ⟨c, C, hc, X₁, h⟩ := cor_6_6 hκ0 hκ1 h64 hε0 hε1 4
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set K := (2 / c) ^ ⌈3 / (4 * (ε / 4))⌉₊ * (⌈3 / (4 * (ε / 4))⌉₊).factorial with hK
  have hK0 : 0 ≤ K := by positivity
  set T := max 1 ((2 / c) * Real.log ((C' * K + 1) / δ)) with hT
  set Lt := max 1 (T ^ (1 / (2 * ε))) with hLt
  refine ⟨max X₁ ⌈(5 : ℝ) ^ Lt⌉₊, fun X hX N₀ a => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX5 : (5 : ℝ) ^ Lt ≤ X :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hX))
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX5
  have hLt' : Lt ≤ L5 X := by
    unfold L5
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos]
    exact hX5
  have hL1 : 1 ≤ L5 X := le_trans (le_max_left _ _) hLt'
  have hT1 : 1 ≤ T := le_max_left _ _
  have hUT : T ≤ L5 X ^ (2 * ε) :=
    le_rpow_of_rpow_inv_le (by positivity) (by linarith) (le_trans (le_max_right _ _) hLt')
  have hbound := h X hX1 N₀ a
  rw [binMom_four] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hJ : (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ 4 ≤ L5 X ^ 6 := by
    have h1 : (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ≤ L5 X ^ ((3 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h2 : (L5 X ^ ((3 : ℝ) / 2)) ^ 4 = L5 X ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
      norm_num
    calc (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ 4 ≤ (L5 X ^ ((3 : ℝ) / 2)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
      _ = L5 X ^ 6 := h2
  have h6 := pow6_mul_exp_le hL1 hc hε0
  have hlogT : Real.log ((C' * K + 1) / δ) ≤ c / 2 * L5 X ^ (2 * ε) := by
    have : (2 / c) * Real.log ((C' * K + 1) / δ) ≤ L5 X ^ (2 * ε) :=
      le_trans (le_max_right _ _) hUT
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
    linarith
  have hexp : Real.exp (-(c / 2 * L5 X ^ (2 * ε))) ≤ δ / (C' * K + 1) := by
    calc Real.exp (-(c / 2 * L5 X ^ (2 * ε))) ≤ Real.exp (-Real.log ((C' * K + 1) / δ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ / (C' * K + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hE0 : 0 ≤ Real.exp (-(c * L5 X ^ (2 * ε))) := (Real.exp_pos _).le
  calc C * (⌊L5 X ^ ((3 : ℝ) / 2 - ε)⌋₊ : ℝ) ^ 4 * Real.exp (-(c * L5 X ^ (2 * ε)))
      ≤ C' * (L5 X ^ 6 * Real.exp (-(c * L5 X ^ (2 * ε)))) := by
        rw [mul_assoc]
        exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hJ hE0) (by positivity) hC'0
    _ ≤ C' * (K * Real.exp (-(c / 2 * L5 X ^ (2 * ε)))) := mul_le_mul_of_nonneg_left h6 hC'0
    _ ≤ C' * (K * (δ / (C' * K + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hK0) hC'0
    _ ≤ δ := by
        rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC'0 hK0]

end ZeroFreePowers
