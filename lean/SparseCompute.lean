/-!
# The searches behind Proposition 5.4 (sparse exponents)

Core-only, compiled to native code. For `n = 4u + r ≥ 336` the last `336` digits of `2^n` form
the stable word `W(u, r) ≡ 2^r 16^u (mod 5^336)`, `≡ 0 (mod 2^336)`. Assigning the base-`5^p`
digits of `u` from the units upward, digit `i` fixes the places `p i + 1, …, p i + p` of `W`.
`search` prunes as soon as a fixed place is zero or the statistic (number of nonzero digits, or
number of runs) exceeds the budget. `allOk` is `true` when no branch survives, for the four
configurations of the paper.
-/

namespace SparseCompute

/-- `b^e mod m` by binary exponentiation. -/
def modPow (b e m : Nat) : Nat :=
  if e = 0 then 1 % m
  else
    let h := modPow b (e / 2) m
    let h2 := h * h % m
    if e % 2 = 0 then h2 else h2 * b % m
termination_by e
decreasing_by omega

/-- A search configuration: runs or weight, budget, width `w`, digits per block `p`. -/
structure SCfg where
  runs : Bool
  limit : Nat
  w : Nat
  p : Nat
  deriving Inhabited

/-- The number of base-`5^p` digits assigned: the least `D` with `p D ≥ w - 1`. -/
def SCfg.D (c : SCfg) : Nat := (c.w - 1 + c.p - 1) / c.p

/-- The multiplier for digit `d` at index `i`: `16^(d 5^(p i)) mod 10^w`. -/
def factor (c : SCfg) (i d : Nat) : Nat := modPow 16 (d * 5 ^ (c.p * i)) (10 ^ c.w)

/-- The table of multipliers. -/
def factorTab (c : SCfg) : Array (Array Nat) :=
  (Array.range c.D).map fun i => (Array.range (5 ^ c.p)).map fun d => factor c i d

def digitAt (x place : Nat) : Nat := x / 10 ^ place % 10

/-- Some place in `[lo, hi)` of `x` is a zero digit. -/
def zeroIn (x lo hi : Nat) : Bool := Nat.any (hi - lo) fun j _ => digitAt x (lo + j) == 0

/-- The DFS. `true` when every branch below this node is pruned. -/
def search (c : SCfg) (F : Array (Array Nat)) : (k i word used prev : Nat) → Bool
  | 0, _, _, _, _ => false
  | k + 1, i, word, used, prev =>
    if used = c.limit && (!c.runs || prev == 0) then zeroIn word 0 c.w
    else Nat.all (5 ^ c.p) fun d _ =>
      let spent := used + (if d != 0 && (!c.runs || d != prev) then 1 else 0)
      decide (c.limit < spent) ||
        (let word' := if d = 0 then word else word * (F.getD i #[]).getD d 0 % 10 ^ c.w
         zeroIn word' (c.p * i + 1) (min c.w (c.p * i + c.p + 1)) ||
           search c F k (i + 1) word' spent d)

/-- The same search, with every branch evaluated in parallel as long as no nonzero digit has
been used (the branches below the first nonzero digit are searched sequentially). -/
def searchPar (c : SCfg) (F : Array (Array Nat)) : (k i word used prev : Nat) → Bool
  | 0, _, _, _, _ => false
  | k + 1, i, word, used, prev =>
    if used = c.limit && (!c.runs || prev == 0) then zeroIn word 0 c.w
    else if used = 0 then
      ((List.range (5 ^ c.p)).map fun d => Task.spawn fun _ =>
        let spent := used + (if d != 0 && (!c.runs || d != prev) then 1 else 0)
        decide (c.limit < spent) ||
          (let word' := if d = 0 then word else word * (F.getD i #[]).getD d 0 % 10 ^ c.w
           zeroIn word' (c.p * i + 1) (min c.w (c.p * i + c.p + 1)) ||
             searchPar c F k (i + 1) word' spent d)).all Task.get
    else search c F (k + 1) i word used prev

/-- The stable word of `u = 0` in phase `r`: `2^w ((2^r · (2^w)⁻¹) mod 5^w)`. -/
def word0 (w r : Nat) : Nat :=
  2 ^ w * (2 ^ r * modPow 2 (4 * 5 ^ (w - 1) - w) (5 ^ w) % 5 ^ w)

/-- No branch survives, in any of the four phases `r`. -/
def allOk (c : SCfg) : Bool :=
  let F := factorTab c
  (List.range 4).all fun r =>
    let w0 := word0 c.w r
    w0 % 10 == 0 || search c F c.D 0 w0 0 0

/-- `allOk`, evaluated in parallel. -/
def allOkPar (c : SCfg) : Bool :=
  let F := factorTab c
  (List.range 4).all fun r =>
    let w0 := word0 c.w r
    w0 % 10 == 0 || searchPar c F c.D 0 w0 0 0

/-- The four configurations of Proposition 5.4. -/
def cfgWeight5 : SCfg := ⟨false, 5, 336, 1⟩
def cfgRuns3 : SCfg := ⟨true, 3, 336, 1⟩
def cfgRuns2b25 : SCfg := ⟨true, 2, 336, 2⟩
def cfgRuns2b125 : SCfg := ⟨true, 2, 336, 3⟩

end SparseCompute
