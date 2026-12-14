/-!
# The computation behind Certificate 4 (affine sums)

This module uses only the Lean core library, so that it can be compiled to native code and
evaluated by `native_decide`. It contains

* the node bounds `K7 m ≥ 10^7 K(m/10240)` (the same rational computation as `KNodes`);
* the `310` balls `β ≡ b (mod 5^(p+1))` covering the units of `ℤ₅` up to sign, each with its
  resolution `(k, p, N)` and number of power iterations;
* `searchWitness`: a floating-point power iteration producing a positive integer witness
  (untrusted);
* `checkBall`: the exact integer check of the one-step inequality for a witness;
* `allBallsOk`: every ball passes.
-/

namespace AffineCompute

/-! ### Node bounds -/

def piLo : Rat := 3141592653589793 / 10 ^ 15

def taylorCosQ (t : Rat) : Rat :=
  let u := t ^ 2
  1 - u / 2 * (1 - u / 12 * (1 - u / 30 * (1 - u / 56 * (1 - u / 90 * (1 - u / 132 *
    (1 - u / 182))))))

def xq (m : Nat) : Rat := piLo * m / 5120
def cosC (m : Nat) : Rat := taylorCosQ (xq m)
def cosE (m : Nat) : Rat := 2 * xq m ^ 16 / 20922789888000 + 1 / 10 ^ 15 * m / 5120
def quad (m : Nat) : Nat := if m ≤ 5120 then m else 10240 - m
def nodeC (m : Nat) : Rat := if quad m ≤ 2560 then cosC (quad m) else -cosC (5120 - quad m)
def nodeE (m : Nat) : Rat := if quad m ≤ 2560 then cosE (quad m) else cosE (5120 - quad m)
def PpolyQ (y : Rat) : Rat := 16 * y ^ 4 + 8 * y ^ 3 - 12 * y ^ 2 - 4 * y + 1
def Kbnd (m : Nat) : Rat := Rat.abs (PpolyQ (nodeC m)) + 660 * nodeE m

/-- `K7 m ≥ 10^7 K(m/10240)`. -/
def K7 (m : Nat) : Nat := (Kbnd m * 10000000).ceil.toNat

/-- The table of `K7` on the nodes `0, …, 10240`. -/
def K7tab : Array Nat := (List.range 10241).toArray.map K7

/-- `K7` read from the table. -/
def Kt (m : Nat) : Nat := K7tab.getD m 0

/-! ### Balls -/

structure Ball where
  b : Nat
  p : Nat
  k : Nat
  N : Nat
  iters : Nat
  deriving Inhabited

/-- The `310` balls, with the resolution at which each is certified. -/
def ballList : List Ball := [
  ⟨16, 3, 5, 64, 25⟩,
  ⟨17, 3, 5, 64, 25⟩,
  ⟨28, 3, 5, 64, 25⟩,
  ⟨19, 3, 5, 64, 25⟩,
  ⟨14, 3, 5, 64, 25⟩,
  ⟨41, 3, 5, 64, 25⟩,
  ⟨38, 3, 5, 64, 25⟩,
  ⟨12, 3, 5, 64, 25⟩,
  ⟨8, 3, 5, 64, 25⟩,
  ⟨29, 3, 5, 64, 25⟩,
  ⟨42, 3, 5, 64, 25⟩,
  ⟨24, 3, 5, 64, 25⟩,
  ⟨21, 3, 5, 64, 25⟩,
  ⟨9, 3, 5, 64, 25⟩,
  ⟨23, 3, 5, 64, 25⟩,
  ⟨11, 3, 5, 64, 25⟩,
  ⟨7, 3, 5, 64, 25⟩,
  ⟨31, 3, 5, 64, 25⟩,
  ⟨18, 3, 5, 64, 25⟩,
  ⟨6, 3, 5, 64, 25⟩,
  ⟨22, 3, 5, 64, 25⟩,
  ⟨46, 3, 5, 64, 25⟩,
  ⟨47, 3, 5, 64, 25⟩,
  ⟨4, 3, 5, 64, 25⟩,
  ⟨44, 3, 5, 64, 25⟩,
  ⟨2, 3, 5, 64, 25⟩,
  ⟨34, 3, 5, 64, 25⟩,
  ⟨33, 3, 5, 64, 25⟩,
  ⟨1, 3, 5, 64, 25⟩,
  ⟨3, 3, 5, 64, 25⟩,
  ⟨32, 3, 5, 64, 25⟩,
  ⟨51, 3, 5, 64, 25⟩,
  ⟨49, 3, 5, 64, 25⟩,
  ⟨27, 3, 5, 64, 25⟩,
  ⟨36, 3, 5, 64, 25⟩,
  ⟨37, 3, 5, 64, 25⟩,
  ⟨53, 3, 5, 64, 25⟩,
  ⟨68, 3, 5, 64, 25⟩,
  ⟨48, 3, 5, 64, 25⟩,
  ⟨71, 3, 5, 64, 25⟩,
  ⟨83, 3, 5, 64, 25⟩,
  ⟨52, 3, 5, 64, 25⟩,
  ⟨81, 3, 5, 64, 25⟩,
  ⟨67, 3, 5, 64, 25⟩,
  ⟨58, 3, 5, 64, 25⟩,
  ⟨62, 3, 5, 64, 25⟩,
  ⟨79, 3, 5, 64, 25⟩,
  ⟨61, 3, 5, 64, 25⟩,
  ⟨56, 3, 5, 64, 25⟩,
  ⟨64, 3, 5, 64, 25⟩,
  ⟨87, 3, 5, 64, 25⟩,
  ⟨73, 3, 5, 64, 25⟩,
  ⟨59, 3, 5, 64, 25⟩,
  ⟨57, 3, 5, 64, 25⟩,
  ⟨63, 3, 5, 64, 25⟩,
  ⟨89, 3, 5, 64, 25⟩,
  ⟨54, 3, 5, 64, 25⟩,
  ⟨91, 3, 5, 64, 25⟩,
  ⟨66, 3, 5, 64, 25⟩,
  ⟨77, 3, 5, 64, 25⟩,
  ⟨72, 3, 5, 64, 25⟩,
  ⟨94, 3, 5, 64, 25⟩,
  ⟨76, 3, 5, 64, 25⟩,
  ⟨74, 3, 5, 64, 25⟩,
  ⟨84, 3, 5, 64, 25⟩,
  ⟨98, 3, 5, 64, 25⟩,
  ⟨69, 3, 5, 64, 25⟩,
  ⟨93, 3, 5, 64, 25⟩,
  ⟨88, 3, 5, 64, 25⟩,
  ⟨92, 3, 5, 64, 25⟩,
  ⟨103, 3, 5, 64, 25⟩,
  ⟨109, 3, 5, 64, 25⟩,
  ⟨96, 3, 5, 64, 25⟩,
  ⟨112, 3, 5, 64, 25⟩,
  ⟨97, 3, 5, 64, 25⟩,
  ⟨122, 3, 5, 64, 25⟩,
  ⟨101, 3, 5, 64, 25⟩,
  ⟨124, 3, 5, 64, 25⟩,
  ⟨99, 3, 5, 64, 25⟩,
  ⟨102, 3, 5, 64, 25⟩,
  ⟨114, 3, 5, 64, 25⟩,
  ⟨107, 3, 5, 64, 25⟩,
  ⟨106, 3, 5, 64, 25⟩,
  ⟨121, 3, 5, 64, 25⟩,
  ⟨104, 3, 5, 64, 25⟩,
  ⟨128, 3, 5, 64, 25⟩,
  ⟨108, 3, 5, 64, 25⟩,
  ⟨113, 3, 5, 64, 25⟩,
  ⟨119, 3, 5, 64, 25⟩,
  ⟨129, 3, 5, 64, 25⟩,
  ⟨118, 3, 5, 64, 25⟩,
  ⟨116, 3, 5, 64, 25⟩,
  ⟨132, 3, 5, 64, 25⟩,
  ⟨126, 3, 5, 64, 25⟩,
  ⟨111, 3, 5, 64, 25⟩,
  ⟨131, 3, 5, 64, 25⟩,
  ⟨123, 3, 5, 64, 25⟩,
  ⟨134, 3, 5, 64, 25⟩,
  ⟨137, 3, 5, 64, 25⟩,
  ⟨127, 3, 5, 64, 25⟩,
  ⟨138, 3, 5, 64, 25⟩,
  ⟨152, 3, 5, 64, 25⟩,
  ⟨133, 3, 5, 64, 25⟩,
  ⟨139, 3, 5, 64, 25⟩,
  ⟨141, 3, 5, 64, 25⟩,
  ⟨136, 3, 5, 64, 25⟩,
  ⟨146, 3, 5, 64, 25⟩,
  ⟨148, 3, 5, 64, 25⟩,
  ⟨163, 3, 5, 64, 25⟩,
  ⟨144, 3, 5, 64, 25⟩,
  ⟨147, 3, 5, 64, 25⟩,
  ⟨142, 3, 5, 64, 25⟩,
  ⟨143, 3, 5, 64, 25⟩,
  ⟨151, 3, 5, 64, 25⟩,
  ⟨149, 3, 5, 64, 25⟩,
  ⟨154, 3, 5, 64, 25⟩,
  ⟨159, 3, 5, 64, 25⟩,
  ⟨162, 3, 5, 64, 25⟩,
  ⟨157, 3, 5, 64, 25⟩,
  ⟨161, 3, 5, 64, 25⟩,
  ⟨158, 3, 5, 64, 25⟩,
  ⟨169, 3, 5, 64, 25⟩,
  ⟨167, 3, 5, 64, 25⟩,
  ⟨171, 3, 5, 64, 25⟩,
  ⟨178, 3, 5, 64, 25⟩,
  ⟨173, 3, 5, 64, 25⟩,
  ⟨174, 3, 5, 64, 25⟩,
  ⟨177, 3, 5, 64, 25⟩,
  ⟨26, 3, 6, 128, 28⟩,
  ⟨184, 3, 5, 64, 25⟩,
  ⟨179, 3, 5, 64, 25⟩,
  ⟨182, 3, 5, 64, 25⟩,
  ⟨186, 3, 5, 64, 25⟩,
  ⟨187, 3, 5, 64, 25⟩,
  ⟨196, 3, 5, 64, 25⟩,
  ⟨193, 3, 5, 64, 25⟩,
  ⟨181, 3, 5, 64, 25⟩,
  ⟨183, 3, 5, 64, 25⟩,
  ⟨191, 3, 5, 64, 25⟩,
  ⟨188, 3, 5, 64, 25⟩,
  ⟨189, 3, 5, 64, 25⟩,
  ⟨192, 3, 5, 64, 25⟩,
  ⟨194, 3, 5, 64, 25⟩,
  ⟨197, 3, 5, 64, 25⟩,
  ⟨208, 3, 5, 64, 25⟩,
  ⟨198, 3, 5, 64, 25⟩,
  ⟨86, 3, 6, 128, 28⟩,
  ⟨209, 3, 5, 64, 25⟩,
  ⟨201, 3, 5, 64, 25⟩,
  ⟨206, 3, 5, 64, 25⟩,
  ⟨202, 3, 5, 64, 25⟩,
  ⟨199, 3, 5, 64, 25⟩,
  ⟨221, 3, 5, 64, 25⟩,
  ⟨213, 3, 5, 64, 25⟩,
  ⟨217, 3, 5, 64, 25⟩,
  ⟨224, 3, 5, 64, 25⟩,
  ⟨218, 3, 5, 64, 25⟩,
  ⟨203, 3, 5, 64, 25⟩,
  ⟨214, 3, 5, 64, 25⟩,
  ⟨216, 3, 5, 64, 25⟩,
  ⟨223, 3, 5, 64, 25⟩,
  ⟨219, 3, 5, 64, 25⟩,
  ⟨211, 3, 5, 64, 25⟩,
  ⟨212, 3, 5, 64, 25⟩,
  ⟨222, 3, 5, 64, 25⟩,
  ⟨231, 3, 5, 64, 25⟩,
  ⟨227, 3, 5, 64, 25⟩,
  ⟨82, 3, 6, 128, 28⟩,
  ⟨228, 3, 5, 64, 25⟩,
  ⟨229, 3, 5, 64, 25⟩,
  ⟨232, 3, 5, 64, 25⟩,
  ⟨247, 3, 5, 64, 25⟩,
  ⟨241, 3, 5, 64, 25⟩,
  ⟨233, 3, 5, 64, 25⟩,
  ⟨236, 3, 5, 64, 25⟩,
  ⟨176, 3, 6, 128, 28⟩,
  ⟨248, 3, 5, 64, 25⟩,
  ⟨237, 3, 5, 64, 25⟩,
  ⟨242, 3, 5, 64, 25⟩,
  ⟨238, 3, 5, 64, 25⟩,
  ⟨246, 3, 5, 64, 25⟩,
  ⟨239, 3, 5, 64, 25⟩,
  ⟨243, 3, 5, 64, 25⟩,
  ⟨244, 3, 5, 64, 25⟩,
  ⟨249, 3, 5, 64, 25⟩,
  ⟨251, 3, 5, 64, 25⟩,
  ⟨256, 3, 5, 64, 25⟩,
  ⟨252, 3, 5, 64, 25⟩,
  ⟨262, 3, 5, 64, 25⟩,
  ⟨261, 3, 5, 64, 25⟩,
  ⟨253, 3, 5, 64, 25⟩,
  ⟨258, 3, 5, 64, 25⟩,
  ⟨259, 3, 5, 64, 25⟩,
  ⟨264, 3, 5, 64, 25⟩,
  ⟨274, 3, 5, 64, 25⟩,
  ⟨267, 3, 5, 64, 25⟩,
  ⟨266, 3, 5, 64, 25⟩,
  ⟨263, 3, 5, 64, 25⟩,
  ⟨278, 3, 5, 64, 25⟩,
  ⟨268, 3, 5, 64, 25⟩,
  ⟨277, 3, 5, 64, 25⟩,
  ⟨272, 3, 5, 64, 25⟩,
  ⟨276, 3, 5, 64, 25⟩,
  ⟨269, 3, 5, 64, 25⟩,
  ⟨271, 3, 5, 64, 25⟩,
  ⟨284, 3, 5, 64, 25⟩,
  ⟨282, 3, 5, 64, 25⟩,
  ⟨164, 3, 6, 128, 28⟩,
  ⟨279, 3, 5, 64, 25⟩,
  ⟨283, 3, 5, 64, 25⟩,
  ⟨292, 3, 5, 64, 25⟩,
  ⟨168, 3, 6, 128, 28⟩,
  ⟨286, 3, 5, 64, 25⟩,
  ⟨297, 3, 5, 64, 25⟩,
  ⟨289, 3, 5, 64, 25⟩,
  ⟨287, 3, 5, 64, 25⟩,
  ⟨288, 3, 5, 64, 25⟩,
  ⟨291, 3, 5, 64, 25⟩,
  ⟨299, 3, 5, 64, 25⟩,
  ⟨207, 3, 6, 128, 28⟩,
  ⟨301, 3, 5, 64, 25⟩,
  ⟨309, 3, 5, 64, 25⟩,
  ⟨296, 3, 5, 64, 25⟩,
  ⟨298, 3, 5, 64, 25⟩,
  ⟨302, 3, 5, 64, 25⟩,
  ⟨303, 3, 5, 64, 25⟩,
  ⟨311, 3, 5, 64, 25⟩,
  ⟨304, 3, 5, 64, 25⟩,
  ⟨204, 3, 6, 128, 28⟩,
  ⟨281, 3, 5, 64, 25⟩,
  ⟨226, 3, 6, 128, 28⟩,
  ⟨308, 3, 5, 64, 25⟩,
  ⟨257, 3, 6, 128, 28⟩,
  ⟨307, 3, 5, 64, 25⟩,
  ⟨172, 3, 6, 128, 28⟩,
  ⟨43, 3, 6, 128, 28⟩,
  ⟨312, 3, 6, 128, 28⟩,
  ⟨273, 3, 7, 128, 30⟩,
  ⟨294, 3, 7, 128, 30⟩,
  ⟨153, 3, 7, 128, 30⟩,
  ⟨2578, 4, 6, 64, 26⟩,
  ⟨1328, 4, 6, 64, 26⟩,
  ⟨1367, 4, 6, 64, 26⟩,
  ⟨791, 4, 6, 64, 26⟩,
  ⟨2666, 4, 6, 64, 26⟩,
  ⟨1263, 4, 6, 64, 26⟩,
  ⟨2041, 4, 6, 64, 26⟩,
  ⟨781, 4, 6, 64, 26⟩,
  ⟨156, 4, 6, 64, 26⟩,
  ⟨78, 4, 6, 64, 26⟩,
  ⟨1992, 4, 6, 64, 26⟩,
  ⟨2656, 4, 6, 64, 26⟩,
  ⟨117, 4, 6, 64, 26⟩,
  ⟨638, 4, 6, 64, 26⟩,
  ⟨742, 4, 6, 64, 26⟩,
  ⟨2617, 4, 6, 64, 26⟩,
  ⟨1406, 4, 6, 64, 26⟩,
  ⟨234, 4, 6, 64, 26⟩,
  ⟨703, 4, 6, 64, 26⟩,
  ⟨2513, 4, 6, 64, 26⟩,
  ⟨1953, 4, 6, 64, 26⟩,
  ⟨859, 4, 6, 64, 26⟩,
  ⟨1484, 4, 6, 64, 26⟩,
  ⟨1289, 4, 6, 64, 26⟩,
  ⟨13, 4, 6, 64, 26⟩,
  ⟨166, 4, 6, 64, 26⟩,
  ⟨2031, 4, 6, 64, 26⟩,
  ⟨2109, 4, 6, 64, 26⟩,
  ⟨664, 4, 6, 64, 26⟩,
  ⟨39, 4, 6, 64, 26⟩,
  ⟨2734, 4, 6, 64, 26⟩,
  ⟨1914, 4, 6, 64, 26⟩,
  ⟨254, 4, 6, 64, 26⟩,
  ⟨1504, 4, 6, 64, 26⟩,
  ⟨931, 4, 6, 64, 26⟩,
  ⟨1556, 4, 6, 64, 26⟩,
  ⟨306, 4, 6, 64, 26⟩,
  ⟨2129, 4, 6, 64, 26⟩,
  ⟨2754, 4, 6, 64, 26⟩,
  ⟨2806, 4, 6, 64, 26⟩,
  ⟨2793, 4, 6, 128, 28⟩,
  ⟨918, 4, 6, 128, 28⟩,
  ⟨1888, 4, 7, 128, 30⟩,
  ⟨879, 4, 7, 128, 30⟩,
  ⟨1543, 4, 7, 128, 30⟩,
  ⟨293, 5, 6, 128, 28⟩,
  ⟨3418, 5, 6, 128, 28⟩,
  ⟨6543, 5, 6, 128, 28⟩,
  ⟨9668, 5, 6, 128, 28⟩,
  ⟨12793, 5, 6, 128, 28⟩,
  ⟨1416, 5, 6, 128, 28⟩,
  ⟨4541, 5, 6, 128, 28⟩,
  ⟨7666, 5, 6, 128, 28⟩,
  ⟨10791, 5, 6, 128, 28⟩,
  ⟨13916, 5, 7, 128, 30⟩,
  ⟨2168, 5, 6, 128, 28⟩,
  ⟨5293, 5, 6, 128, 28⟩,
  ⟨8418, 5, 6, 128, 28⟩,
  ⟨11543, 5, 6, 128, 28⟩,
  ⟨14668, 5, 6, 1024, 38⟩,
  ⟨2181, 5, 6, 128, 28⟩,
  ⟨5306, 5, 6, 128, 28⟩,
  ⟨8431, 5, 6, 128, 28⟩,
  ⟨11556, 5, 6, 128, 28⟩,
  ⟨14681, 5, 6, 128, 28⟩,
  ⟨2539, 5, 6, 128, 28⟩,
  ⟨5664, 5, 6, 128, 28⟩,
  ⟨8789, 5, 6, 128, 28⟩,
  ⟨11914, 5, 6, 128, 28⟩,
  ⟨15039, 5, 6, 128, 28⟩]

/-! ### The exact check -/

def pad7 (N : Nat) : Nat := (2369 * 10000000 + 8 * (10 * N) ^ 2 - 1) / (8 * (10 * N) ^ 2)
def inv2 (p : Nat) : Nat := (5 ^ p + 1) / 2
def c0Of (b a d0 : Nat) : Nat := (a + 4 * b * d0) % 5
def qOf (b p a atop d0 h0 : Nat) : Nat :=
  ((a + atop * 5 ^ p + (5 ^ (p + 1) - 1) * (b % 5 ^ (p + 1)) * d0 + (5 ^ (p + 1) - h0)) %
    5 ^ (p + 1) / 5 * inv2 p) % 5 ^ p
def ulOf (k u d0 : Nat) : Nat := (u + 2 ^ (k + 4) - d0) / 2 * 3277 % 2 ^ (k - 1)

/-- The digits `d₀ ∈ [1, 9]` with `d₀ ≡ u (mod 2)`. -/
def digitList (u : Nat) : List Nat := if u % 2 = 0 then [2, 4, 6, 8] else [1, 3, 5, 7, 9]

def wIdx (B : Ball) (u a i : Nat) : Nat := (u * 5 ^ B.p + a) * B.N + i

/-- The data of one digit `d₀`: `(c₀, u', q₀, q₁)`. -/
structure DigitData where
  c0 : Nat
  ul : Nat
  q0 : Nat
  q1 : Nat

def digitData (B : Ball) (u a atop d0 : Nat) : DigitData :=
  ⟨c0Of B.b a d0, ulOf B.k u d0, qOf B.b B.p a atop d0 (c0Of B.b a d0),
    qOf B.b B.p a atop d0 (c0Of B.b a d0 + 5)⟩

/-- The maximum of the witness over the unknown top binary digit of `v'`. -/
def Umax (B : Ball) (W : Array Nat) (ul q c : Nat) : Nat :=
  max (W.getD (wIdx B ul q c) 0) (W.getD (wIdx B (ul + 2 ^ (B.k - 1)) q c) 0)

/-- The three sums of a row. -/
structure RowAcc where
  sL : Nat
  sR : Nat
  sW : Nat

def rowStep (B : Ball) (W : Array Nat) (i : Nat) (acc : RowAcc) (dd : DigitData) : RowAcc :=
  let p1 := dd.c0 * B.N + i
  let p2 := (dd.c0 + 5) * B.N + i
  let g := 1024 / B.N
  let w1 := Umax B W dd.ul dd.q0 (p1 / 10)
  let w2 := Umax B W dd.ul dd.q1 (p2 / 10)
  ⟨acc.sL + Kt (g * p1) * w1 + Kt (g * p2) * w2,
   acc.sR + Kt (g * p1 + g) * w1 + Kt (g * p2 + g) * w2,
   acc.sW + w1 + w2⟩

def rowVal (B : Ball) (W : Array Nat) (ds : List DigitData) (i : Nat) : Nat :=
  let r := ds.foldl (rowStep B W i) ⟨0, 0, 0⟩
  max r.sL r.sR + pad7 B.N * r.sW

/-- **The exact check for one ball.** With `η = 1.6978` and scale `10^7`, every row satisfies
`rowVal ≤ 10 · 10^7 · η · W`, and `10^7/4.602 ≤ W ≤ 10^7`. -/
def checkU (B : Ball) (W : Array Nat) (u : Nat) : Bool :=
  Nat.all (5 ^ B.p) fun a _ => Nat.all 5 fun atop _ =>
    let ds := (digitList u).map (digitData B u a atop)
    Nat.all B.N fun i _ => decide (rowVal B W ds i ≤ 169780000 * W.getD (wIdx B u a i) 0)

def checkBall (B : Ball) (W : Array Nat) : Bool :=
  Nat.all (2 ^ B.k * 5 ^ B.p * B.N) (fun j _ =>
    decide (10000000000 ≤ 4602 * W.getD j 0) && decide (W.getD j 0 ≤ 10000000)) &&
  ((List.range (2 ^ B.k)).map fun u => Task.spawn fun _ => checkU B W u).all Task.get

/-! ### The witness search (floating point, untrusted) -/

def searchWitness (B : Ball) : Array Nat := Id.run do
  let S2 := 2 ^ B.k
  let S2h := S2 / 2
  let S5 := 5 ^ B.p
  let N := B.N
  let g := 1024 / N
  let sl := S5 * N
  let KF : FloatArray := ⟨K7tab.map fun x => x.toFloat / 10000000.0⟩
  let padF := (pad7 N).toFloat / 10000000.0
  -- digit data per (u, a, atop, digit)
  let mut dC0 : Array Nat := Array.mkEmpty (S2 * S5 * 25)
  let mut dUl : Array Nat := Array.mkEmpty (S2 * S5 * 25)
  let mut dQ0 : Array Nat := Array.mkEmpty (S2 * S5 * 25)
  let mut dQ1 : Array Nat := Array.mkEmpty (S2 * S5 * 25)
  for u in [0:S2] do
    for a in [0:S5] do
      for atop in [0:5] do
        for di in [0:5] do
          let d0 := if u % 2 = 0 then 2 * di + 2 else 2 * di + 1
          let c0 := c0Of B.b a d0
          dC0 := dC0.push c0
          dUl := dUl.push (ulOf B.k u d0)
          dQ0 := dQ0.push (qOf B.b B.p a atop d0 c0)
          dQ1 := dQ1.push (qOf B.b B.p a atop d0 (c0 + 5))
  -- the iterate, one slice of length `S5 * N` per `u`; no normalization is needed in `Float`
  let ones : FloatArray := ⟨Array.replicate sl 1.0⟩
  let mut M : Array FloatArray := Array.replicate S2 ones
  for step in [0:B.iters] do
    let U : Array FloatArray := (Array.range S2h).map fun ul => Id.run do
      let s1 := M[ul]!
      let s2 := M[ul + S2h]!
      let mut out : FloatArray := FloatArray.emptyWithCapacity sl
      for idx in [0:sl] do
        let v1 := s1.get! idx
        let v2 := s2.get! idx
        out := out.push (if v1 > v2 then v1 else v2)
      return out
    let tasks := (List.range S2).map fun u => Task.spawn fun _ => Id.run do
      let nd := if u % 2 = 0 then 4 else 5
      let Mu := M[u]!
      let mut out : FloatArray := FloatArray.emptyWithCapacity sl
      let mut mxu : Float := 0.0
      for a in [0:S5] do
        for i in [0:N] do
          let mut best : Float := 0.0
          for atop in [0:5] do
            let mut sL : Float := 0.0
            let mut sR : Float := 0.0
            let mut sW : Float := 0.0
            for di in [0:nd] do
              let base := ((u * S5 + a) * 5 + atop) * 5 + di
              let c0 := dC0[base]!
              let Uul := U[dUl[base]!]!
              let p1 := c0 * N + i
              let p2 := (c0 + 5) * N + i
              let w1 := Uul.get! (dQ0[base]! * N + p1 / 10)
              let w2 := Uul.get! (dQ1[base]! * N + p2 / 10)
              sL := sL + KF.get! (g * p1) * w1 + KF.get! (g * p2) * w2
              sR := sR + KF.get! (g * (p1 + 1)) * w1 + KF.get! (g * (p2 + 1)) * w2
              sW := sW + w1 + w2
            let v := (if sL > sR then sL else sR) + padF * sW
            if v > best then best := v
          let v := best / 10.0
          out := out.push v
          let r := v / Mu.get! (a * N + i)
          if r > mxu then mxu := r
      return (out, mxu)
    let res := tasks.map Task.get
    let mut mx : Float := 0.0
    for r in res do
      if r.2 > mx then mx := r.2
    -- as in the C++ certifier, stop before replacing the iterate once the ratio is small
    if mx < 1.6978 - 0.00008 && step ≥ 6 then break
    M := (res.map (·.1)).toArray
  let mut maxM : Float := 0.0
  for Mu in M do
    for idx in [0:sl] do
      let x := Mu.get! idx
      if x > maxM then maxM := x
  let mut W : Array Nat := Array.mkEmpty (S2 * sl)
  for Mu in M do
    for idx in [0:sl] do
      let v := (Mu.get! idx / maxM * 10000000.0).round.toUInt64.toNat
      W := W.push (if v < 1 then 1 else v)
  return W

/-- The balls cover every unit modulo `5^6` up to sign. -/
def coverOk : Bool :=
  (List.range 15625).all fun r => r % 5 == 0 || ballList.any fun B =>
    r % 5 ^ (B.p + 1) == B.b % 5 ^ (B.p + 1) || (15625 - r) % 5 ^ (B.p + 1) == B.b % 5 ^ (B.p + 1)

/-- The parameters of every ball are admissible. -/
def ballsOk : Bool :=
  ballList.all fun B => decide (1 ≤ B.k ∧ B.k ≤ 15 ∧ 1 ≤ B.p ∧ B.p ≤ 5 ∧ 0 < B.N ∧
    1024 / B.N * B.N = 1024)

/-- One ball: search for a witness and check it exactly. -/
def ballOk (B : Ball) : Bool := checkBall B (searchWitness B)

/-- **All balls**, one after another (each ball is checked in parallel internally). -/
def allBallsOk (_ : Unit) : Bool := ballList.all ballOk

end AffineCompute
