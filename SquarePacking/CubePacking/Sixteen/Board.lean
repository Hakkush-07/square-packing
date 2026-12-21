module

public import SquarePacking.CubePacking.Sixteen.Reading

/-! # From labelled side configurations to the common face -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

set_option linter.concreteInstances false

variable {q : Tiles}

namespace Owners

def covered (o : Sixteen.Owners q) (v : Vertex) :=
  ∃ i, (∀ e, o.mid e ≠ i) ∧ patch (cornerAt o.view v) ⊆ (q i).closedTile

def rectangles (o : Sixteen.Owners q) (e : Fin 12) :=
  wings o.view (edgeLabel e) (q (o.mid e))

theorem avoids_patch (o : Sixteen.Owners q) {v} (h : o.covered v) (e : Fin 12) :
    Disjoint (q (o.mid e)).closedTile (patch (cornerAt o.view v)) := by
  obtain ⟨i, ne, sub⟩ := h
  exact (o.apart (ne e)).mono_right sub

theorem avoids_wings (o : Sixteen.Owners q) {e} (h : o.rectangles e) {t} (ne : o.mid t ≠ o.mid e) :
    missedWings o.view e (q (o.mid t)) := by
  intro f hf u r hu hr hit
  exact Set.disjoint_left.mp (o.apart ne) hit (h f hf u r hu hr)

/-- The alternatives with D on the positive y or z side in the side census. -/
def sidePattern (o : Sixteen.Owners q) (b : Bool) : Prop :=
  let v : Vertex := if b then 5 else 3
  let e : Fin 12 := if b then 8 else 5
  let t : Fin 12 := if b then 4 else 3
  let i : Direction := if b then 2 else 1
  o.covered 7 ∧ ((o.covered v ∧ (o.rectangles e ∨ o.rectangles 11)) ∨
    (o.rectangles e ∧ o.rectangles 11 ∧ o.rectangles t ∧
      location o.view (.inr (v,i)) ∈ (q (o.mid t)).closedTile))

theorem side_forbidden (o : Sixteen.Owners q) (b : Bool) (p : o.sidePattern b) :
    sideExclusions o.view (q (o.mid 7)) b := by
  have ne : o.mid 7 ≠ o.mid 11 := fun h => (by decide : ¬_) ((o.same 7 11).mp h)
  have he : o.mid 7 ≠ o.mid (if b then 8 else 5) := by
    rw [Ne, o.same]
    cases b <;> decide
  have ht : o.mid 7 ≠ o.mid (if b then 4 else 3) := by
    rw [Ne, o.same]
    cases b <;> decide
  unfold sideExclusions
  obtain ⟨seven, rest⟩ := p
  refine ⟨o.avoids_patch seven _, ?_⟩
  rcases rest with ⟨corner, h⟩ | ⟨a,d,c,hit⟩
  · exact .inl ⟨o.avoids_patch corner _,
      h.imp (fun w => o.avoids_wings w he) (fun w => o.avoids_wings w ne)⟩
  · exact .inr ⟨o.avoids_wings a he, o.avoids_wings d ne, o.avoids_wings c ht,
      fun h => Set.disjoint_left.mp (o.apart ht) h hit⟩

end Owners

/-- Half of the directed rectangles of edge 7, towards vertex 7. -/
def halfWing (s : View) (p : UnitCube) : Prop :=
  ∀ f, incident (edgeLabel 7) f → ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
    ∀ r ∈ Set.Icc (0 : ℝ) (1 / 10),
    edgeOffset s (edgeLabel 7) f (sign (cornerAt s 7) (permute s 2) * t) r ∈ p.closedTile

/-- The exceptional eight empty-centre rows all give this test on y+. -/
structure HalfRow (o : Sixteen.Owners q) : Prop where
  face : o.mid 5 = o.face 3
  test : takesFace o.view (edgeLabel 5) 3 (q (o.mid 5))
  axis : principal o.view 3 (q (o.mid 5))
  two : o.covered 2
  three : o.covered 3
  six : o.rectangles 6
  eleven : o.rectangles 11
  half : halfWing o.view (q (o.mid 7))

/-- In the signed view (y,-z,x) the repeated half is forbidden to
the owner of edge 5. It also misses both full rectangle pairs. -/
structure HalfTest (s : View) (t : UnitCube) : Prop where
  one : ∀ e, midpoint s (edgeLabel e) ∈ t.closedTile ↔ e = 5
  face : takesFace s (edgeLabel 5) 3 t
  axis : principal s 3 t
  two : Disjoint t.closedTile (patch (cornerAt s 2))
  three : Disjoint t.closedTile (patch (cornerAt s 3))
  six : missedWings s 6 t
  eleven : missedWings s 11 t
  half : ∀ f, incident (edgeLabel 7) f → ∀ u ∈ Set.Icc (0 : ℝ) (1 / 5),
    ∀ r ∈ Set.Icc (0 : ℝ) (1 / 10),
    edgeOffset s (edgeLabel 7) f (sign (cornerAt s 7) (permute s 2) * u) r ∉ t.closedTile

theorem HalfRow.forbidden {o : Sixteen.Owners q} (h : HalfRow o) :
    HalfTest o.view (q (o.mid 5)) := by
  refine ⟨?_, h.test, h.axis, o.avoids_patch h.two _, o.avoids_patch h.three _,
    o.avoids_wings h.six ?_, o.avoids_wings h.eleven ?_, ?_⟩
  · intro e
    rw [o.midpoint_mem, o.same]
    simp [eq_comm]
  · rw [Ne, o.same]; decide
  · rw [Ne, o.same]; decide
  · have ne : o.mid 5 ≠ o.mid 7 := by rw [Ne, o.same]; decide
    intro f hf u hu r hr hit
    exact Set.disjoint_left.mp (o.apart ne) hit (h.half f hf u hu r hr)

structure BoardChecks : Prop where
  empty : ∀ {q} (o : Sixteen.Owners q), (misses q).card = 5 → Balanced q →
    (∀ f, o.face f ≠ o.mid 7) → HalfRow o
  half : ∀ s t, t.closedTile ⊆ container 3 → ¬HalfTest s t
  negative : ∀ s t (f : Face), f.val % 2 = 0 → t.closedTile ⊆ container 3 → ¬ThreeMarks s t f
  side : ∀ {q} (o : Sixteen.Owners q), (misses q).card = 5 → Balanced q →
    ∀ b : Bool, o.face (if b then 5 else 3) = o.mid 7 → o.sidePattern b
  width : ∀ s t (b : Bool), t.closedTile ⊆ container 3 →
    ThreeMarks s t (if b then 5 else 3) → ¬sideExclusions s t b
  common : ∀ {q} (o : Sixteen.Owners q), (misses q).card = 5 → ∀ B : Balanced q,
    o.face 1 = o.mid 7 → o.triangle ⊆ (q (o.mid 7)).closedTile → ∃ c, Reading o B c

variable [Orientation.Cover] [Transverse.Cover] [FaceTest.Cover]
  [Patch.Oblique.Certificate] [Patch.Triangle.Cover]

theorem BoardChecks.reduction (h : BoardChecks) (ownership : OwnershipChecks)
    (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R)) (a : AssignmentChecks) :
    FaceTests ∧ AssignmentRules := by
  refine ⟨⟨?_, h.negative, ?_, h.width⟩, ?_⟩
  · intro q o
    obtain ⟨five, ⟨B⟩, _⟩ := ownership.classify flat tilted a o.position
    by_contra! no
    exact h.half _ _ (o.contained _) (h.empty o five B no).forbidden
  · intro q o b side
    obtain ⟨five, ⟨B⟩, _⟩ := ownership.classify flat tilted a o.position
    exact o.side_forbidden b (h.side o five B b side)
  · intro q o first triangle
    obtain ⟨five, ⟨B⟩, _⟩ := ownership.classify flat tilted a o.position
    obtain ⟨c, r⟩ := h.common o five B first triangle
    exact ⟨c, r.legal o.position.budgets five first, r.realized⟩

end SquarePacking.CubePacking.Sixteen
