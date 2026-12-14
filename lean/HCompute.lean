/-!
# The six-digit certificate for `dim_H H` (Theorem 7.1)

Core-only, compiled to native code. `hTab j` lists, for `c < 10^j`, the number `f_j(c)` of
zero-free `j`-digit words `w` for which `(109376 w + c) mod 10^j` is also a zero-free `j`-digit
word. `hCheck` verifies `29349 f_6(c) ≤ 237870 f_5(c mod 10^5)` for every `c < 10^6`.
-/

namespace HCompute

/-- `2^k mod 10^6` for every positive multiple `k` of `12500`. -/
def hM : Nat := 109376

/-- The contribution of the units digit `d`. -/
def hTerm (prev : Array Nat) (P c d : Nat) : Nat :=
  if (hM * d + c) % 10 = 0 then 0 else prev.getD ((hM * d + c) / 10 % P) 0

/-- `f_{j+1}(c) = ∑_{d=1}^{9} [10 ∤ Md + c] f_j(⌊(Md + c)/10⌋)`. -/
def hStep (prev : Array Nat) (P c : Nat) : Nat :=
  hTerm prev P c 1 + hTerm prev P c 2 + hTerm prev P c 3 + hTerm prev P c 4 +
    hTerm prev P c 5 + hTerm prev P c 6 + hTerm prev P c 7 + hTerm prev P c 8 + hTerm prev P c 9

/-- The table of `f_j(c)`, `c < 10^j`. -/
def hTab : Nat → Array Nat
  | 0 => #[1]
  | j + 1 =>
    let prev := hTab j
    Array.ofFn (n := 10 ^ (j + 1)) fun c => hStep prev (10 ^ j) c.val

/-- The certificate: `29349 f_6(c) ≤ 237870 f_5(c mod 10^5)` for all `c < 10^6`. -/
def hCheck (_ : Unit) : Bool :=
  let t5 := hTab 5
  let t6 := hTab 6
  (List.range (10 ^ 6)).all fun c => 29349 * t6.getD c 0 ≤ 237870 * t5.getD (c % 10 ^ 5) 0

end HCompute
