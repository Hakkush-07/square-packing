module

public import SquarePacking.CubePacking.Geometry.Axes
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Basic

/-! # Integer tests for a split corner

Scale the centre coordinates by 500. The possible misses and the two
horizontal wall inequalities are affine in those coordinates. Each leaf
supplies nonnegative multipliers for a contradiction. The orientation
parameters use homogeneous Bernstein coefficients of degrees 2, 4, 2.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo

structure V (K : Type) where
  x : K
  y : K
  z : K
  w : K

structure Case where
  positive : Bool
  along : Bool
  across : Bool
  face : Axis
  facePos : Bool
  shift : Axis
  shiftPos : Bool
  useShift : Bool

structure Mix where
  chord : ℕ
  face : ℕ
  left : ℕ
  right : ℕ
  shift : ℕ

section
variable {K : Type} [CommRing K]

def signOf (b : Bool) : K := if b then 1 else -1
def bit (b : Bool) : K := if b then 1 else 0

def pick (i : Axis) (x y z : K) :=
  (bit (i == 0)) * x + (bit (i == 1)) * y + (bit (i == 2)) * z

/-- Horizontal components of the three columns and their vertical magnitudes. -/
def X (a b g : V K) (i : Axis) := pick i (g.y * a.x * b.w)
  (-(a.x * g.x * b.x) - a.y * b.y * g.w) (-(a.x * g.x * b.y) + a.y * b.x * g.w)

def Y (a b g : V K) (i : Axis) := pick i (g.y * a.y * b.w)
  (-(a.y * g.x * b.x) + a.x * b.y * g.w) (-(a.y * g.x * b.y) - a.x * b.x * g.w)

def Z (a b g : V K) (i : Axis) := pick i (g.x * a.w * b.w) (g.y * b.x * a.w) (g.y * b.y * a.w)

def score (d : Case) (m : Mix) (a b g : V K) : V K :=
  let q := a.w * b.w * g.w
  let j := d.face
  let k := d.shift
  let r := (m.face : K) * signOf d.facePos
  let t := (m.shift : K) * signOf d.shiftPos
  let e : K := signOf d.positive
  let p := (m.chord : K) * bit d.across * a.x * g.w * b.w
  let l := (m.chord : K) * bit d.along * a.y * g.w * b.w
  let h := (m.chord : K) * a.w * (500 * g.y * b.z - 250 * (b.x + b.y) * g.w)
  let f := (m.face : K)
  let s := (m.shift : K)
  let v := (m.left : K) + (m.right : K)
  ⟨l + r * X a b g j + t * X a b g k - 2 * v * q,
   -p + e * (r * Y a b g j + t * Y a b g k),
   f * Z a b g j - s * Z a b g k,
   290 * p + h - 250 * (f + s) * q + s * 300 * Z a b g k -
     t * (50 * X a b g k + 250 * e * Y a b g k) +
     v * (1000 * q - 500 * (X a b g 0 - X a b g 1)) +
     ((m.right : K) - (m.left : K)) * 500 * X a b g 2⟩

def eval (p : V K) (u y z : K) := p.x * u + p.y * y + p.z * z + p.w

def V.plus (p q : V K) : V K := ⟨p.x + q.x, p.y + q.y, p.z + q.z, p.w + q.w⟩
def V.product (p q : V K) : V K := ⟨p.x * q.w, p.y * q.w, p.x * q.y, p.w * q.w⟩
end

def scale : ℤ := 128

structure Range where
  lo : ℤ
  hi : ℤ

namespace Range
variable (r : Range)

def lower : Range := ⟨r.lo, (r.lo + r.hi) / 2⟩
def upper : Range := ⟨(r.lo + r.hi) / 2, r.hi⟩

def polar (x y : ℤ) : V ℤ := ⟨scale ^ 2 - x * y, (x + y) * scale, 0, scale ^ 2 + x * y⟩
def quad : Fin 3 → V ℤ
  | 0 => polar r.lo r.lo
  | 1 => (polar r.lo r.hi).plus (polar r.lo r.hi)
  | 2 => polar r.hi r.hi

def quart : Fin 5 → V ℤ
  | 0 => (r.quad 0).product (r.quad 0)
  | 1 => ((r.quad 0).product (r.quad 1)).plus ((r.quad 1).product (r.quad 0))
  | 2 => (((r.quad 0).product (r.quad 2)).plus ((r.quad 1).product (r.quad 1))).plus
      ((r.quad 2).product (r.quad 0))
  | 3 => ((r.quad 1).product (r.quad 2)).plus ((r.quad 2).product (r.quad 1))
  | 4 => (r.quad 2).product (r.quad 2)
end Range

structure Box where
  a : Range
  b : Range
  g : Range

def root : Box := ⟨⟨0, scale⟩, ⟨0, scale⟩, ⟨0, scale⟩⟩

def Box.cut (q : Box) (i : Axis) (r : Bool) : Box :=
  let f := if r then Range.upper else Range.lower
  if i = 0 then {q with a := f q.a}
  else if i = 1 then {q with b := f q.b} else {q with g := f q.g}

def accepts (p : V ℤ) : Bool :=
  decide (max (115 * p.x) (250 * p.x) + max (170 * p.y) (200 * p.y) +
    max 0 (97 * p.z) + p.w ≤ 0)

inductive Tree where
  | leaf (m : Mix)
  | split (i : Axis) (l r : Tree)

def checkLeaf (q : Box) (d : Case) (m : Mix) : Bool :=
  decide (0 < m.chord + m.face + m.shift ∧ (d.useShift = true ∨ m.shift = 0) ∧
    ∀ i j k, accepts (score d m (q.a.quad i) (q.b.quart j) (q.g.quad k)) = true)

def Tree.check (d : Case) : Tree → Box → Bool
  | .leaf m, q => checkLeaf q d m
  | .split i l r, q => l.check d (q.cut i false) && r.check d (q.cut i true)

end SquarePacking.CubePacking.Seventeen.Transverse
