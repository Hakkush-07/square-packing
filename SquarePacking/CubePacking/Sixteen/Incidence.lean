module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Bitwise

/-! # Incidences on the common face in the sixteen-cube proof

Vertex labels are the three sign bits in x, y, z order. Edges are ordered
by their endpoints. The repeated owner has edges 7 and 10 on face 1.
All finite choices here concern the other ten edges.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Sixteen

def endpoints : List (Nat × Nat) :=
  [(0,1), (0,2), (0,4), (1,3), (1,5), (2,3),
   (2,6), (3,7), (4,5), (4,6), (5,7), (6,7)]

def singleEdges : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 9, 11]

def onFace (v f : Nat) : Bool := v.testBit (f / 2) == f.testBit 0

def ends (e : Nat) : List Nat :=
  let p := endpoints[e]!
  [p.1, p.2]

def edgeOnFace (e f : Nat) : Bool := (ends e).all (onFace · f)

def mask (labels : List Nat) : Nat := labels.foldl (fun n v => n ||| (1 <<< v)) 0

/-- Edge/face and edge/vertex sets are encoded by bits at 6e+f and 8e+v.
Pair and single assignments have separate masks. Arrow directions are
forgotten at this stage, as in the geometric exclusion tests. -/
structure Row where
  available : Nat
  arrows : Nat
  faces : Nat
  pairs : Nat
  groups : Nat
  deriving DecidableEq, Repr, Inhabited

def relationMask (width : Nat) (pairs : List (Nat × Nat)) : Nat :=
  mask (pairs.map fun (e, v) => width * e + v)

/-- All ordered choices of one value for each key. -/
def assignments {α β : Type} (options : α → List β) : List α → List (List β)
  | [] => [[]]
  | a :: as =>
    let tails := assignments options as
    (options a).flatMap fun v => tails.map (v :: ·)

private theorem assignments_length {α β : Type} (options : α → List β) {keys : List α}
    {values : List β} (h : values ∈ assignments options keys) : values.length = keys.length := by
  induction keys generalizing values with
  | nil => simpa [assignments] using h
  | cons a keys ih =>
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨rest, ht, rfl⟩ := List.mem_map.mp hv
    simp [ih ht]

/-- Free vertices off the common face, plus its sole free vertex 1. -/
def cornerChoices (a : Nat) : List (List Nat) :=
  ([0, 2, 4, 6].sublistsLen (2 + a)).map (1 :: ·)

def touches (e : Nat) (vs : List Nat) : Bool := (ends e).any vs.contains

/-- Both directed and grouped edges contribute to their two incident faces. -/
def contributingChoices (a k : Nat) (s : List Nat) : List (List Nat) :=
  (singleEdges.filter (touches · s)).sublistsLen (5 + 3 * a + k)

def baseCharge (s w : List Nat) (f : Nat) : Nat :=
  ((List.range 8).countP fun v => onFace v f && !s.contains v) +
    (w.countP (edgeOnFace · f))

def deficientFaces (s w : List Nat) : List Nat :=
  (List.range 6).filter fun f => baseCharge s w f == 4

def balanced (a k : Nat) (s w : List Nat) : Bool :=
  baseCharge s w 1 == 5 && (List.range 6).all (fun f =>
    let n := baseCharge s w f
    n == 4 || n == 5) && (deficientFaces s w).length == 5 - 3 * a - 2 * k

/-- A face with four units needs one assignment from a distinct single edge. -/
def faceChoices (s w : List Nat) : List (List Nat) :=
  (assignments (fun f => singleEdges.filter fun e => !w.contains e && edgeOnFace e f)
    (deficientFaces s w)).filter (fun es => decide es.Nodup)

/-- Give each remaining edge a distinct pair of still unused face centres. -/
def pairChoices (unused : List Nat) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | k + 1 => unused.flatMap fun f => (unused.filter (f < ·)).flatMap fun g =>
    (pairChoices (unused.filter fun i => i != f && i != g) k).map ((f,g) :: ·)

def centreOK (a : Nat) (unused : List Nat) (p : List (Nat × Nat)) : Bool :=
  a == 0 || (List.range 3).all fun i => unused.any fun f =>
    f / 2 == i && !(p.any fun (j,l) => f == j || f == l)

def otherMidpoints (w u : List Nat) : List Nat :=
  singleEdges.filter fun e => !w.contains e && !u.contains e

def remainingFaces (s w : List Nat) : List Nat :=
  (List.range 6).filter fun f => f != 1 && !(deficientFaces s w).contains f

/-- The face test prohibits opposite arrows on an assigned face. An isolated
available corner cannot take three arrows. Each group uses a distinct target. -/
def arrowsOK (s w g v : List Nat) : Bool := Id.run do
  let free := s.filter fun x => !v.contains x
  let arrows := w.filter fun e => !g.contains e
  let validFaces := (deficientFaces s w).all fun f =>
    let faceArrows := arrows.filter (edgeOnFace · f)
    faceArrows.all fun e => faceArrows.all fun t => touches t (ends e)
  let validCorners := free.all fun x =>
    (arrows.countP fun e => (ends e).contains x) < 3 ||
      [1, 2, 4].any fun i => s.contains (x ^^^ i)
  return decide v.Nodup && arrows.all (touches · free) && validFaces && validCorners

def groupChoices (k : Nat) (s w : List Nat) : List (List Nat × List Nat) := do
  let h ← List.range ((4 - k) / 2 + 1)
  let g ← w.sublistsLen h
  let v ← assignments (fun e => (ends e).filter s.contains) g
  if arrowsOK s w g v then return (g, v) else []

def encode (s w u : List Nat) (p : List (Nat × Nat)) (g v : List Nat) : Row :=
  let paired := (otherMidpoints w u).zip p
  ⟨mask s, mask (w.filter fun e => !g.contains e),
   relationMask 6 (u.zip (deficientFaces s w)),
   relationMask 6 (paired.flatMap fun (e,j,l) => [(e,j), (e,l)]),
   relationMask 8 (g.zip v)⟩

/-- Necessary local conditions on a list of physical assignments, before any
numerical tests on the repeated owner or its neighbours. -/
structure Choices where
  central : Nat
  pairCount : Nat
  free : List Nat
  contributors : List Nat
  assigned : List Nat
  paired : List (Nat × Nat)
  grouped : List Nat
  targets : List Nat

def Choices.row (c : Choices) : Row :=
  encode c.free c.contributors c.assigned c.paired c.grouped c.targets

structure Choices.Legal (c : Choices) : Prop where
  central : c.central ≤ 1
  owners : c.contributors.length + c.assigned.length + c.pairCount = 10
  faceCentres : c.assigned.length + 2 * c.pairCount + 3 * c.central + 1 ≤ 6
  capacity : 3 * (5 - c.central) + 2 * c.contributors.length + c.assigned.length ≤ 30
  corners : c.free ∈ cornerChoices c.central
  contributors : c.contributors.Sublist (singleEdges.filter (touches · c.free))
  charge : ∀ f ∈ List.range 6, baseCharge c.free c.contributors f = 4 ∨
    baseCharge c.free c.contributors f = 5
  common : baseCharge c.free c.contributors 1 = 5
  assigned : c.assigned ∈ faceChoices c.free c.contributors
  paired : c.paired ∈ pairChoices (remainingFaces c.free c.contributors) c.pairCount
  centre : centreOK c.central (remainingFaces c.free c.contributors) c.paired = true
  lightBudget : 2 * c.grouped.length + c.pairCount ≤ 4
  grouped : c.grouped.Sublist c.contributors
  targets : c.targets ∈ assignments (fun e => (ends e).filter c.free.contains) c.grouped
  directions : arrowsOK c.free c.contributors c.grouped c.targets = true

/-- Ten single-midpoint tiles, six face centres and thirty face-charge units
force equality in both counts. -/
theorem Choices.counts {c : Choices} (h : c.Legal) :
    c.pairCount < 3 - c.central ∧ c.contributors.length = 5 + 3 * c.central + c.pairCount ∧
      c.assigned.length = 5 - 3 * c.central - 2 * c.pairCount := by
  have := h.central
  have := h.owners
  have := h.faceCentres
  have := h.capacity
  omega

def rowsAt (a k : Nat) (s : List Nat) : List Row := do
  let w ← contributingChoices a k s
  if !balanced a k s w then [] else
    let u ← faceChoices s w
    let p ← (pairChoices (remainingFaces s w) k).filter (centreOK a (remainingFaces s w))
    let g ← groupChoices k s w
    return encode s w u p g.1 g.2

theorem Choices.mem_rowsAt {c : Choices} (h : c.Legal) :
    c.row ∈ rowsAt c.central c.pairCount c.free := by
  obtain ⟨_, hw, hf⟩ := c.counts h
  have ha := assignments_length _ (List.mem_filter.mp h.assigned).1
  have hc : balanced c.central c.pairCount c.free c.contributors = true := by
    simp only [balanced, h.common, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨List.all_eq_true.mpr (fun f hm => ?_), ha.symm.trans hf⟩
    rcases h.charge f hm with he | he <;> simp [he]
  have hg : (c.grouped, c.targets) ∈ groupChoices c.pairCount c.free c.contributors := by
    apply List.mem_flatMap.mpr
    have := h.lightBudget
    refine ⟨_, List.mem_range.mpr (show c.grouped.length < (4-c.pairCount)/2+1 by omega), ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨_, List.mem_sublistsLen.mpr ⟨h.grouped, rfl⟩, ?_⟩
    exact List.mem_flatMap.mpr ⟨_, h.targets, by simp [h.directions]⟩
  apply List.mem_flatMap.mpr
  refine ⟨_, List.mem_sublistsLen.mpr ⟨h.contributors, hw⟩, ?_⟩
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_flatMap.mpr
  refine ⟨_, h.assigned, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_, List.mem_filter.mpr ⟨h.paired, h.centre⟩, ?_⟩
  exact List.mem_flatMap.mpr ⟨_, hg, .head _⟩

end SquarePacking.CubePacking.Sixteen
