module

/-! # Homogeneous forms for the two signs of the transverse minor

Each quadrant is parametrized by the tangent of half the angle. The negative
minor with a positive second transverse entry forces the first parameter to
be no greater than the second, hence the substitution a = t b.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
section
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [Pow α Nat] [∀ n : Nat, OfNat α n]

def cosine (a : α) := 1 - a^2
def sine (a : α) := 2 * a
def denom (a : α) := 1 + a^2

def forward (e : Bool) (j a b g : α) :=
  let A := cosine a
  let B := sine a
  let P := denom a
  let U := cosine b
  let V := sine b
  let Q := denom b
  let c := cosine g
  let s := sine g
  let R := denom g
  let w := B * s * Q + if e then B * c * U + A * V * R + j * (B * c * V - A * U * R)
    else j * (B * c * U - A * V * R) + (B * c * V + A * U * R)
  let h := (if e then A * c * V else -(A * c * V)) + B * U * R
  20*(U+V)*P^2*Q*R - 31*s*U*V*P^2 - 11*U*h*P - 20*A*(2*P*Q*R-w)*Q

def backward (j t b g : α) :=
  let a := t * b
  let A := cosine a
  let B := sine a
  let P := denom a
  let U := cosine b
  let V := sine b
  let Q := denom b
  let c := cosine g
  let s := sine g
  let R := denom g
  40 * ((U + V) * P - (A + B) * Q) * P * Q * R + 40 * A * B * s * Q^2 - 31 * s * U * V * P^2 +
    (20 * (1 + j) * B * Q - 11 * U * P) * (A * c * V - B * U * R)

end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
