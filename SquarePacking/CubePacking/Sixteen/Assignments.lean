module

public import SquarePacking.CubePacking.Sixteen.Face
public import SquarePacking.CubePacking.Sixteen.Cases

/-! # Physical realizations of the sixteen-cube incidence lists -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen

open Seventeen (View Vertex Face)

/-- A signed face on which the centre coordinate has maximal magnitude. -/
def principal (s : View) (f : Face) (t : UnitCube) : Prop :=
  let g := Seventeen.faceAt s f
  let x := t.center (Fin.ofNat 3 (g.val / 2)) - 3 / 2
  ∀ i, |t.center i - 3 / 2| ≤ if g.val % 2 = 1 then x else -x

/-- Relate the checkers' bit masks to a single configuration of actual tiles.
Ordinary corners belong to tiles missing every midpoint. Each arrow owns its
shifted mark and both edge rectangles. A grouped edge owns a shifted triple. -/
structure Realizes {q : Tiles} (o : Owners q) (r : Row) : Prop where
  common : o.face 1 = o.mid 7
  ordinary : ∀ v : Vertex, r.available.testBit v.val = false →
    ∃ t, (∀ e, o.mid e ≠ t) ∧ Seventeen.patch (Seventeen.cornerAt o.view v) ⊆ (q t).closedTile
  central : (List.range 8).countP r.available.testBit = 4 →
    ∃ t, (∀ e, o.mid e ≠ t) ∧ Seventeen.Central (q t) ∧
      ∀ f, (∀ e, o.mid e ≠ o.face f) → o.face f = t
  directed : ∀ e : Fin 12, r.arrows.testBit e.val = true →
    ∃ v : Vertex, v.val ∈ ends e.val ∧ r.available.testBit v.val = true ∧
      Seventeen.location o.view (.inr (v, Seventeen.along (edgeLabel e))) ∈
        (q (o.mid e)).closedTile ∧ Seventeen.wings o.view (edgeLabel e) (q (o.mid e))
  group : ∀ (e : Fin 12) (v : Vertex), r.groups.testBit (8 * e.val + v.val) = true →
    Seventeen.tripleAt (q (o.mid e)) (Seventeen.cornerAt o.view v)
  principalDouble : principal o.view 1 (q (o.mid 7))
  arrowSingle : ∀ e : Fin 12, r.arrows.testBit e.val = true →
    ¬Seventeen.fullEnd o.view (edgeLabel e) (q (o.mid e))
  principalFace : ∀ (e : Fin 12) (f : Face), r.faces.testBit (6 * e.val + f.val) = true →
    principal o.view f (q (o.mid e)) ∧ ¬Seventeen.fullEnd o.view (edgeLabel e) (q (o.mid e))
  faceOwners : ∀ (e : Fin 12) (f : Face), e ≠ 7 → e ≠ 10 →
    (o.mid e = o.face f ↔ r.faces.testBit (6 * e.val + f.val) = true ∨
      r.pairs.testBit (6 * e.val + f.val) = true)
  faceTest : ∀ (e : Fin 12) (f : Face), r.faces.testBit (6 * e.val + f.val) = true →
    Seventeen.takesFace o.view (edgeLabel e) f (q (o.mid e))

/-- Geometry supplies the local face counts and assignments. The census
theorem derives membership in the table from these conditions. -/
def AssignmentRules : Prop := ∀ {q} (o : Owners q), o.face 1 = o.mid 7 →
  o.triangle ⊆ (q (o.mid 7)).closedTile → ∃ c : Choices, c.Legal ∧ Realizes o c.row

def Entry.inView (entry : Entry) (reflected : Bool) : Row :=
  if reflected then entry.reflected else entry.row

theorem Owners.enumerated {q} (o : Owners q) (f : FaceTests) (a : AssignmentRules) :
    ∃ entry ∈ caseTable, ∃ b : Bool, Realizes o (entry.inView b) := by
  obtain ⟨c, legal, real⟩ := a o (o.commonFace f) (o.triangle_subset f)
  obtain ⟨entry, member, he | he⟩ := c.classified legal
  · exact ⟨entry, member, false, by simpa only [Entry.inView, Bool.false_eq_true,
      ↓reduceIte, ← he] using real⟩
  · exact ⟨entry, member, true, by simpa only [Entry.inView, ↓reduceIte, ← he] using real⟩

/-- Faces held by the owner of edge 0 in the four short-reach rows. -/
def reachFaces (b : Bool) : List Face := if b then [5, 2] else [3, 4]

/-- Edges whose rectangle vertices supply the exclusions in fourshort.py. -/
def reachEdges (b : Bool) : List (Fin 12) := if b then [2, 4, 8] else [1, 3, 5]

private abbrev CommonBits (r : Row) :=
  (∀ v ∈ ([3, 5, 7] : List Vertex), r.available.testBit v.val = false) ∧
    ∀ i ∈ ([3, 4] : List (Fin 12)), r.arrows.testBit i.val = true

private abbrev ReachBits (r : Row) (b : Bool) :=
  (∀ f : Face, (r.faces.testBit f.val = true ∨ r.pairs.testBit f.val = true) ↔
    f ∈ reachFaces b) ∧ ∀ i ∈ reachEdges b, r.arrows.testBit i.val = true

private theorem probeBits (e : Entry) (he : e ∈ caseTable) (b : Bool) :
    CommonBits (e.inView b) ∧ (e.obstruction = .shortReach → ReachBits (e.inView b) b) := by
  have table : (caseTable.all fun entry => [false, true].all fun swap =>
      decide (CommonBits (entry.inView swap) ∧
        (entry.obstruction = .shortReach → ReachBits (entry.inView swap) swap))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table e he) b
    (by cases b <;> decide))

private theorem Realizes.missesDirected {q} {o : Owners q} {r : Row} (hr : Realizes o r)
    {t : Fin 16} {e : Fin 12} (hd : r.arrows.testBit e.val = true) (ne : t ≠ o.mid e) :
    missedWings o.view e (q t) := by
  obtain ⟨_, _, _, _, wings⟩ := hr.directed e hd
  intro f hf u v hu hv old
  exact Set.disjoint_left.mp (o.apart ne) old (wings f hf u v hu hv)

/-- The three corner patches and two pairs of rectangles forbidden to D in reach.py. -/
structure CommonObstacles {q} (o : Owners q) : Prop where
  corners : ∀ v ∈ ([3, 5, 7] : List Vertex),
    Disjoint (q (o.mid 7)).closedTile (Seventeen.patch (Seventeen.cornerAt o.view v))
  rectangles : ∀ i ∈ ([3, 4] : List (Fin 12)), missedWings o.view i (q (o.mid 7))

theorem Realizes.commonObstacles {q} {o : Owners q} {e : Entry} {b : Bool}
    (hr : Realizes o (e.inView b)) (he : e ∈ caseTable) : CommonObstacles o := by
  obtain ⟨covered, arrows⟩ := (probeBits e he b).1
  constructor
  · intro v hv
    obtain ⟨t, apart, patch⟩ := hr.ordinary v (covered v hv)
    exact (o.apart (apart 7)).mono_right patch
  · intro i hi
    apply hr.missesDirected (arrows i hi)
    intro same
    have ne : ∀ j ∈ ([3, 4] : List (Fin 12)), (7 : Fin 12) ≠ j ∧ j ≠ 10 := by decide
    have facts := ne i hi
    simpa [facts.1, facts.2] using (o.same 7 i).mp same

/-- The prescribed faces and forbidden rectangles for the edge-0 neighbor. -/
structure ReachNeighbour {q} (o : Owners q) (b : Bool) : Prop where
  faces : ∀ f : Face, Seventeen.location o.view (.inl f) ∈ (q (o.mid 0)).closedTile ↔
    f ∈ reachFaces b
  midpoints : ∀ i, Seventeen.midpoint o.view (edgeLabel i) ∈ (q (o.mid 0)).closedTile ↔ i = 0
  rectangles : ∀ i ∈ reachEdges b, missedWings o.view i (q (o.mid 0))

theorem Realizes.reachNeighbour {q} {o : Owners q} {e : Entry} {b : Bool}
    (hr : Realizes o (e.inView b)) (he : e ∈ caseTable) (h : e.obstruction = .shortReach) :
    ReachNeighbour o b := by
  obtain ⟨faces, arrows⟩ := (probeBits e he b).2 h
  constructor
  · intro f
    exact (o.face_mem _ f).trans <|
      (hr.faceOwners 0 f (by decide) (by decide)).trans (by simpa using faces f)
  · intro i
    rw [o.midpoint_mem, o.same]
    simp [eq_comm]
  · intro i hi
    apply hr.missesDirected (arrows i hi)
    intro same
    have ne : ∀ swap j, j ∈ reachEdges swap → (0 : Fin 12) ≠ j := by decide
    simpa [ne b i hi] using (o.same 0 i).mp same

end SquarePacking.CubePacking.Sixteen
