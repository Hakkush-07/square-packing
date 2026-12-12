module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Forms

/-! # A variant of the chord estimate for a larger transverse offset

When the transverse width is at least 8/5, add one tenth of 8/5 minus
that width to the polynomial lower bound before subdivision.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
section
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [Pow α Nat] [∀ n : Nat, OfNat α n]

def extra (i j a b g : α) :=
  let A := cosine a
  let B := sine a
  let P := denom a
  let U := cosine b
  let V := sine b
  let Q := denom b
  let c := cosine g
  let s := sine g
  let R := denom g
  let w := A * s * Q + i * (A * c * U - B * V * R) + A * c * V + B * U * R
  let z := B * s * Q + B * c * U + A * V * R + j * (B * c * V - A * U * R)
  50 * (U + V) * P^2 * Q * R - 20 * B * P * Q^2 * R - 50 * A * (2 * P * Q * R - z) * Q -
    83 * s * U * V * P^2 + P * Q * (8 * P * Q * R - 5 * w)

end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
