module

public import SquarePacking.CubePacking.SixFace.Arithmetic
public import SquarePacking.CubePacking.Dichotomy.Grid

/-! # Checking a dyadic orientation certificate

Each nonterminal box splits in both direction cosines. A terminal symbol
selects a test or a rational rotation of the first section frame. The search
can suggest these symbols independently of the checker.
-/

@[expose] public section

namespace SquarePacking.CubePacking.SixFace

open Dichotomy (Box)

namespace BoxTest

def bounds (q : Box) : Bounds :=
  let d : Rat := q.scale
  ⟨max (q.aLo / d) (1 / 2), q.aHi / d, q.bLo / d, q.bHi / d, q.cLo / d, q.cHi / d⟩

def out (B : Bounds) : Bool :=
  decide (B.bHi < B.cLo ∨ B.aHi < B.bLo ∨ 1 < B.bLo ^ 2 + B.cLo ^ 2 ∨ B.aHi < 1 / 2)

def alignedRadius (q : Box) : Rat := Nat.sqrt (q.scale ^ 2 - q.cHi ^ 2) / (q.scale : Rat)
def upperRadius (q : Box) : Rat := (Nat.sqrt (q.scale ^ 2 - q.cLo ^ 2) + 1 : Nat) / (q.scale : Rat)
def diagonalRadius (q : Box) : Rat :=
  Nat.sqrt ((2 * q.scale ^ 2 - (q.bHi + q.cHi) ^ 2) / 2) / (q.scale : Rat)

def alignedCapacity (B : Bounds) (r : Rat) : Rat :=
  B.aLo + B.bLo + B.cLo - 2 * (B.aHi * B.bHi + B.cHi * (1 - B.cLo ^ 2)) / r

def diagonalCapacity (B : Bounds) (r : Rat) : Rat :=
  let t := B.bHi + B.cHi
  let u := B.bLo + B.cLo
  let n := B.aHi * max (B.aHi * t) (B.bHi - B.cLo) + B.bHi * max (1 - B.bLo * u) B.aHi +
    B.cHi * max (1 - B.cLo * u) B.aHi
  B.aLo + B.bLo + B.cLo - n / r

def aligned (B : Bounds) (r : Rat) : Bool :=
  decide (0 < r ∧ r ^ 2 ≤ 1 - B.cHi ^ 2 ∧ 2 * B.aHi * B.cHi ≤ B.bLo * (1 - B.cHi ^ 2))

def diagonal (B : Bounds) (r : Rat) : Bool :=
  let t := B.bHi + B.cHi
  decide (0 < r ∧ 2 * r ^ 2 ≤ 2 - t ^ 2 ∧ t * (1 + 2 * B.cHi ^ 2) ≤ 4 * B.cLo ∧
    2 * (B.aHi * t) ^ 2 ≤ 2 - t ^ 2)

structure Interval where
  lo : Rat
  hi : Rat

def Interval.scale (t : Rat) (I : Interval) : Interval :=
  ⟨min (t * I.lo) (t * I.hi), max (t * I.lo) (t * I.hi)⟩

def Interval.add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Interval.absUpper (I : Interval) : Rat := max (max I.lo (-I.lo)) (max I.hi (-I.hi))

def rowWidth (I J : Interval) (co si r : Rat) : Rat :=
  ((I.scale co |>.add (J.scale si)).absUpper + (I.scale (-si) |>.add (J.scale co)).absUpper) / r

def cosParam (t : Rat) : Rat := (1 - t ^ 2) / (1 + t ^ 2)
def sinParam (t : Rat) : Rat := 2 * t / (1 + t ^ 2)

def rotatedWidths (B : Bounds) (low high t : Rat) : Rat × Rat × Rat :=
  let co := cosParam t
  let si := sinParam t
  ⟨rowWidth ⟨-B.bHi, -B.bLo⟩ ⟨-B.aHi * B.cHi, -B.aLo * B.cLo⟩ co si low,
   rowWidth ⟨B.aLo, B.aHi⟩ ⟨-B.bHi * B.cHi, -B.bLo * B.cLo⟩ co si low,
   high * (max co (-co) + max si (-si))⟩

def rotatedCapacity (B : Bounds) (w : Rat × Rat × Rat) : Rat :=
  B.aLo * (1 - w.1) + B.bLo * (1 - w.2.1) + B.cLo * (1 - w.2.2)

def rotated (B : Bounds) (low high : Rat) (w : Rat × Rat × Rat) : Bool :=
  decide (0 < low ∧ low ^ 2 ≤ 1 - B.cHi ^ 2 ∧ 0 ≤ high ∧ 1 - B.cLo ^ 2 ≤ high ^ 2 ∧
    w.1 ≤ 1 ∧ w.2.1 ≤ 1 ∧ w.2.2 ≤ 1)

/-- O, N, C, F, A and D denote exclusion, the near-axis region, a direct
cap test, and the three basic capacity tests. Other symbols encode the
signed rational rotation parameter `j/128` as the code point `256 + 53 + j`. -/
def accepts (mode : Cut) (q : Box) (tag : Char) : Bool :=
  let B := bounds q
  q.boundsOK &&
    (if tag = 'O' then out B
     else if tag = 'N' then decide (97 / 100 ≤ B.aLo)
     else if tag = 'C' then B.score mode 0
     else if tag = 'F' then decide (9 / 10 ≤ B.aLo) &&
       B.withCapacity mode (B.aLo - B.bHi - B.cHi)
     else if tag = 'A' then aligned B (alignedRadius q) &&
       B.withCapacity mode (alignedCapacity B (alignedRadius q))
     else if tag = 'D' then diagonal B (diagonalRadius q) &&
       B.withCapacity mode (diagonalCapacity B (diagonalRadius q))
     else
       let t := ((tag.toNat : Rat) - 309) / 128
       let w := rotatedWidths B (alignedRadius q) (upperRadius q) t
       rotated B (alignedRadius q) (upperRadius q) w && B.withCapacity mode (rotatedCapacity B w))

end BoxTest

/-- Preorder traversal. A plus sign requests four children in the order
lower/lower, lower/upper, upper/lower, upper/upper. -/
def replay (mode : Cut) : Nat → Box → List Char → Option (List Char)
  | _, _, [] => none
  | 0, q, tag :: rest =>
    if tag ≠ '+' && BoxTest.accepts mode q tag then some rest else none
  | n + 1, q, tag :: rest =>
    if tag = '+' then do
      let a ← replay mode n (q.child false false) rest
      let b ← replay mode n (q.child false true) a
      let c ← replay mode n (q.child true false) b
      replay mode n (q.child true true) c
    else if BoxTest.accepts mode q tag then some rest else none

/-- Maximum depths of the two recorded subdivisions. -/
def Cut.maxDepth : Cut → Nat
  | .halfStrip => 9
  | .onePlane => 12

/-- The standalone checker must consume exactly one full tree starting at the root. -/
def check (mode : Cut) (input : List Char) : Bool :=
  decide (replay mode mode.maxDepth Box.root input = some [])

/-- The finite input for one of the six-face transfers. -/
def Replay (mode : Cut) : Prop :=
  ∃ input : List Char, check mode input = true

/-- A finite cover whose every leaf passes its own arithmetic test. -/
inductive Covered (mode : Cut) : Box → Prop where
  | leaf {q : Box} {tag : Char} (ok : BoxTest.accepts mode q tag = true) : Covered mode q
  | split {q : Box} (ll : Covered mode (q.child false false))
      (lu : Covered mode (q.child false true)) (ul : Covered mode (q.child true false))
      (uu : Covered mode (q.child true true)) : Covered mode q

theorem covered_of_replay {mode : Cut} {n : Nat} {q : Box} {input rest : List Char}
    (h : replay mode n q input = some rest) : Covered mode q := by
  induction n generalizing q input rest with
  | zero =>
    cases input with
    | nil => simp [replay] at h
    | cons tag tail =>
      simp only [replay] at h
      split at h
      · exact .leaf (Bool.and_eq_true_iff.mp ‹_›).2
      · contradiction
  | succ n ih =>
    cases input with
    | nil => simp [replay] at h
    | cons tag tail =>
      simp only [replay] at h
      split at h
      · rcases e₁ : replay mode n (q.child false false) tail with _ | t₁
        · simp [e₁] at h
        rcases e₂ : replay mode n (q.child false true) t₁ with _ | t₂
        · simp [e₁, e₂] at h
        rcases e₃ : replay mode n (q.child true false) t₂ with _ | t₃
        · simp [e₁, e₂, e₃] at h
        exact .split (ih e₁) (ih e₂) (ih e₃) (ih (by simpa [e₁, e₂, e₃] using h))
      · by_cases ok : BoxTest.accepts mode q tag = true
        · exact Covered.leaf (tag := tag) ok
        · simp only [ite_eq_right ok, reduceCtorEq] at h

theorem Replay.covered {mode : Cut} (h : Replay mode) : Covered mode Box.root := by
  obtain ⟨input, ok⟩ := h
  unfold check at ok
  exact covered_of_replay (of_decide_eq_true ok)

theorem halfStrip_covered (h : Replay .halfStrip) : Covered .halfStrip Box.root := h.covered

theorem onePlane_covered (h : Replay .onePlane) : Covered .onePlane Box.root := h.covered

end SquarePacking.CubePacking.SixFace
