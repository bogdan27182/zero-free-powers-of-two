import ZeroFreePowers.Progression

/-!
# The zero-free powers of two below `2^1536` (Section 8)

The only exponents `n < 1536` for which `2^n` has no decimal zero are the `36` known ones,
`0, …, 9, 13, …, 86` (`zeroFree_lt_1536_iff`), checked by the kernel. The paper's exhaustive
searches through exponent `10^13` are not formalized.
-/

namespace ZeroFreePowers

/-- The `36` known zero-free exponents. -/
def knownExceptions : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 19, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36,
    37, 39, 49, 51, 67, 72, 76, 77, 81, 86]

def smallExceptionsCheck : Bool :=
  (List.range 1536).all fun n => hasZeroDigit (2 ^ n) == !(knownExceptions.contains n)

theorem smallExceptionsCheck_eq_true : smallExceptionsCheck = true := by decide +kernel

/-- **The zero-free powers below `2^1536`.** -/
theorem zeroFree_lt_1536_iff {n : ℕ} (hn : n < 1536) :
    NoZeroDigit (2 ^ n) ↔ n ∈ knownExceptions := by
  have h := smallExceptionsCheck_eq_true
  unfold smallExceptionsCheck at h
  rw [List.all_eq_true] at h
  have hn' := h n (List.mem_range.2 hn)
  rw [beq_iff_eq] at hn'
  rw [← not_iff_not, ← hasZeroDigit_iff, hn']
  simp

theorem knownExceptions_length : knownExceptions.length = 36 := rfl

end ZeroFreePowers
