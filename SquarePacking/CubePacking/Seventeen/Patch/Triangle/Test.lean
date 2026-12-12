module

public import SquarePacking.CubePacking.Seventeen.Patch.Vertices

/-! # An integer certificate for three simultaneous facet violations

The vertical row of the signed frame lies on the unit sphere. The tree covers
a half cube containing one of q and −q. Each leaf either misses the sphere
or supplies positive weights that work on the whole centre polygon.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle

structure Vec (K : Type) where
  a : K
  b : K
  c : K

namespace Vec
variable {K : Type} [CommRing K] (u v : Vec K)

def total := u.a + u.b + u.c
def dot := u.a * v.a + u.b * v.b + u.c * v.c
def sq := dot u u
def cross : Vec K := ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

/-- Displacements multiplied by 2000 and by the respective weights. -/
def first (x : K) : Vec K := ⟨x * u.a, (x - 1000) * u.b, (x - 1550) * u.c⟩
def second (y : K) : Vec K := ⟨(y - 1000) * u.a, y * u.b, (y - 1550) * u.c⟩
end Vec

def scale : ℤ := 65536

structure Interval where
  lo : ℤ
  hi : ℤ

namespace Interval
variable (i : Interval)
def mid := (i.lo + i.hi) / 2
def left : Interval := ⟨i.lo, i.mid⟩
def right : Interval := ⟨i.mid, i.hi⟩
def mag := max i.hi (-i.lo)
def small := max 0 (max i.lo (-i.hi))
def times (k : ℤ) : Interval := ⟨min (k * i.lo) (k * i.hi), max (k * i.lo) (k * i.hi)⟩
def plus (j : Interval) : Interval := ⟨i.lo + j.lo, i.hi + j.hi⟩
end Interval

structure Box where
  x : Interval
  y : Interval
  z : Interval

def root : Box := ⟨⟨0, scale⟩, ⟨-scale, scale⟩, ⟨-scale, scale⟩⟩

def weights (i : Char) : Vec ℤ :=
  if i == 'a' then ⟨4, 3, 4⟩ else if i == 'b' then ⟨4, 1, 9⟩ else
  if i == 'c' then ⟨4, 2, 2⟩ else if i == 'd' then ⟨4, 1, 3⟩ else
  if i == 'e' then ⟨4, 1, 4⟩ else if i == 'f' then ⟨4, 1, 5⟩ else
  if i == 'g' then ⟨4, 3, 3⟩ else if i == 'h' then ⟨4, 1, 2⟩ else
  if i == 'i' then ⟨4, 2, 3⟩ else ⟨1, 1, 1⟩

def branch (i : Char) := i == 'x' || i == 'y' || i == 'z'

namespace Box
variable (q : Box)

def lower (i : Char) : Box :=
  if i == 'x' then {q with x := q.x.left}
  else if i == 'y' then {q with y := q.y.left} else {q with z := q.z.left}

def upper (i : Char) : Box :=
  if i == 'x' then {q with x := q.x.right}
  else if i == 'y' then {q with y := q.y.right} else {q with z := q.z.right}

def dot (v : Vec ℤ) :=
  ((q.x.times v.a).plus (q.y.times v.b)).plus (q.z.times v.c)
def small : Vec ℤ := ⟨q.x.small, q.y.small, q.z.small⟩
def big : Vec ℤ := ⟨q.x.mag, q.y.mag, q.z.mag⟩

/-- Lower bound on 2 scale² ‖q‖₁, using the unit norm to tighten the box. -/
def floorSum := max (2 * scale^2) (2 * scale * q.small.total + scale^2 - q.small.sq)
def gap (w : Vec ℤ) :=
  2 * scale^3 * w.total - (4 * scale^2 - q.floorSum) * (q.dot w).mag

def upperSq (a b : Vec ℤ) :=
  (a.sq + b.sq) * scale^2 - (q.dot a).small^2 - (q.dot b).small^2 +
    2 * scale * (q.dot (a.cross b)).mag

def vertex (w : Vec ℤ) (x y : ℤ) : Bool :=
  decide (4 * scale^4 * q.upperSq (w.first x) (w.second y) ≤ 1000000 * (q.gap w)^2)

def polygon (w : Vec ℤ) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧ 0 ≤ q.gap w) &&
  q.vertex w 740 740 && q.vertex w 740 770 && q.vertex w 786 1000 &&
  q.vertex w 990 1000 && q.vertex w 995 995

def accepts (i : Char) : Bool :=
  if i == '-' then decide (scale^2 < q.small.sq ∨ q.big.sq < scale^2)
  else q.polygon (weights i)
end Box

/-- Each internal node specifies the coordinate to bisect. -/
inductive Covered : Box → Prop
  | leaf (q : Box) (i : Char) (h : q.accepts i = true) : Covered q
  | split (q : Box) (i : Char) (l : Covered (q.lower i)) (r : Covered (q.upper i)) : Covered q

def replay : ℕ → Box → List Char → Option (List Char)
  | _, _, [] => none
  | 0, q, i :: rest => if !branch i && q.accepts i then some rest else none
  | n + 1, q, i :: rest =>
    if !branch i then
      if q.accepts i then some rest else none
    else do
      let r ← replay n (q.lower i) rest
      replay n (q.upper i) r

theorem covered_of_replay {n : ℕ} {q : Box} {input rest : List Char}
    (h : replay n q input = some rest) : Covered q := by
  induction n generalizing input rest q with
  | zero =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · exact .leaf _ i (Bool.and_eq_true_iff.mp (by assumption : (!branch i) && q.accepts i)).2
      · cases h
  | succ n ih =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · split at h
        · exact .leaf _ i (by assumption)
        · cases h
      · cases e : replay n (q.lower i) tail with
        | none => simp [e] at h
        | some r =>
          have hr : replay n (q.upper i) r = some rest := by simpa [e] using h
          exact .split _ i (ih e) (ih hr)

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
