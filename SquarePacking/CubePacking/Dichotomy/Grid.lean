module

public import SquarePacking.CubePacking.Dichotomy.Expressions

/-! # Dyadic subdivision of the two smaller direction cosines

A box encloses the second and third components. The unit-sphere equation gives
bounds on the first. Integer square roots propose those bounds and two capacity
witnesses. Each proposed bound is checked by polynomial comparisons.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy

structure Box where
  i : Nat
  j : Nat
  n : Nat
deriving Repr

namespace Box

def scale (q : Box) : Nat := 128 * q.n
def bLo (q : Box) : Nat := 128 * q.i
def cLo (q : Box) : Nat := 128 * q.j
def bHi (q : Box) : Nat := q.bLo + 128
def cHi (q : Box) : Nat := q.cLo + 128

def aLo (q : Box) : Nat := Nat.sqrt (q.scale ^ 2 - (q.bHi ^ 2 + q.cHi ^ 2))
def aHi (q : Box) : Nat := Nat.sqrt (q.scale ^ 2 - (q.bLo ^ 2 + q.cLo ^ 2)) + 1

def boundsOK (q : Box) : Bool :=
  (decide (q.aLo = 0) || decide (q.aLo ^ 2 + q.bHi ^ 2 + q.cHi ^ 2 ≤ q.scale ^ 2)) &&
    decide (q.scale ^ 2 ≤ q.aHi ^ 2 + q.bLo ^ 2 + q.cLo ^ 2)

def intervals (q : Box) (k r : Int) : Variable → Interval :=
  inputs ⟨q.aLo, q.aHi⟩ ⟨q.bLo, q.bHi⟩ ⟨q.cLo, q.cHi⟩
    (Interval.point q.scale) (Interval.point k) (Interval.point r)

def witness (q : Box) (radius numerator : Nat) : Int × Int :=
  let den := q.scale * radius
  let upper := (numerator + den - 1) / den
  ((q.aLo + q.bLo + q.cLo : Nat) - (upper : Int), radius)

def alignedWitness (q : Box) : Int × Int :=
  let d := q.scale
  let r := Nat.sqrt (d ^ 2 - q.cHi ^ 2)
  let n := 2 * (q.aHi * q.bHi * d + q.cHi * (d ^ 2 - q.cLo ^ 2))
  witness q r n

def diagonalWitness (q : Box) : Int × Int :=
  let d := q.scale
  let s := q.bLo + q.cLo
  let t := q.bHi + q.cHi
  let r := Nat.sqrt ((2 * d ^ 2 - t ^ 2) / 2)
  let n := q.aHi * max (q.aHi * t) ((q.bHi - q.cLo) * d) +
    q.bHi * max (d ^ 2 - q.bLo * s) (q.aHi * d) +
    q.cHi * max (d ^ 2 - q.cLo * s) (q.aHi * d)
  witness q r n

def accepts (q : Box) (test : Test) (w : Int × Int) : Bool :=
  let env := q.intervals w.1 w.2
  test.check env && enough.check env

def terminal (q : Box) : Bool :=
  q.boundsOK &&
    (decide (q.aHi < q.bLo) || decide (q.bHi < q.cLo) || decide (9 * q.scale ≤ 10 * q.aLo) ||
      bottom.check (q.intervals 0 0) || q.accepts aligned q.alignedWitness ||
      q.accepts diagonal q.diagonalWitness)

def child (q : Box) (b c : Bool) : Box :=
  ⟨2 * q.i + b.toNat, 2 * q.j + c.toNat, 2 * q.n⟩

def cover : Nat → Box → Bool
  | 0, q => q.terminal
  | depth + 1, q =>
    q.terminal || (cover depth (q.child false false) && cover depth (q.child false true) &&
      cover depth (q.child true false) && cover depth (q.child true true))

def root : Box := ⟨0, 0, 1⟩

end Box

/-- The exact finite check evaluated by the standalone checker. -/
def check : Bool := Box.cover 12 Box.root

/-- The sole external input for the two-face transfer. -/
def Covered : Prop := check = true

end SquarePacking.CubePacking.Dichotomy
