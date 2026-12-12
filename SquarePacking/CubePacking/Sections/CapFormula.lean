module

/-! # Truncated powers for the uniform cap formula

The same function runs over the rationals in the certificate checker and over
the reals in the volume calculation in `UniformCaps`.
-/

@[expose] public section

namespace SquarePacking.CubePacking.UniformCap

-- The executable verifier needs only the arithmetic operations in Lean's core.
-- The real and rational instances use these very same definitions.
variable {R : Type _} [OfNat R 0] [LT R] [DecidableLT R] [Pow R Nat]

/-- At degree zero the value at the origin is zero, as required by a strict cut. -/
def truncated (n : Nat) (z : R) : R :=
  if 0 < z then z ^ n else 0

/-- Successive finite differences of a truncated power. Zero widths act as the identity. -/
def formula [DecidableEq R] [Sub R] [Mul R] [Div R] [NatCast R] :
    List R → Nat → R → R
  | [], n, z => truncated n z
  | a :: as, n, z =>
    if a = 0 then formula as n z
    else (formula as (n + 1) z - formula as (n + 1) (z - a)) / (a * (n + 1 : Nat))

end SquarePacking.CubePacking.UniformCap
