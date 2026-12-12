module

public import SquarePacking.CubePacking.Seventeen.Roles

/-! # The point one fifth of a unit from an edge midpoint

Here the four-point implication is phrased for a single tile. The conversion
to a relay across four different owners uses only disjointness. -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Atom

/-- The ordinary four-point test and the extension allowing a far shifted mark.
At the far end it suffices that one transverse shifted mark is absent. -/
def FourPoint : Prop :=
  ∀ (q : UnitCube) (s : View) (v : Vertex) (i j : Direction), i ≠ j →
    let u := other v i
    let o := other v j
    let r := other u j
    q.closedTile ⊆ container 3 → mids q = {edgeAt s (edge v i)} →
    takesFace s (edge v i) (side v (third i j)) q →
    location s (.inr (v, i)) ∉ q.closedTile →
    (∃ l : Direction, l ≠ i ∧ location s (.inr (u, l)) ∉ q.closedTile) →
    fifth s v i ∈ q.closedTile ∨ fifth s o i ∈ q.closedTile ∨
      fifth s u j ∈ q.closedTile ∨ fifth s r j ∈ q.closedTile

/-- The point just beyond a corner in its k-th coordinate. -/
def beyond (s : View) (v : Vertex) (k : Direction) := probe s v k (1 / 50)

/-- The tile cannot meet either occupied rectangle. -/
def avoidsWings (s : View) (e : Edge) (q : UnitCube) : Prop :=
  ∀ f, incident e f → ∀ t r : ℝ, |t| ≤ 1 / 5 → r ∈ Set.Icc (0 : ℝ) (1 / 10) →
    edgeOffset s e f t r ∉ q.closedTile

def tip (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  q.closedTile ⊆ container 3 ∧ mids q = {edgeAt s (edge v i)} ∧
  pointsTo s v i q ∧ ¬fullEnd s (edge v i) q ∧
  Disjoint q.closedTile (patch (cornerAt s (other v i)))

def faceCase (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) : Prop :=
  q.closedTile ⊆ container 3 ∧ mids q = {edgeAt s (edge v i)} ∧
  takesFace s (edge v i) (side v (third i j)) q ∧
  Disjoint q.closedTile (patch (cornerAt s v)) ∧
  Disjoint q.closedTile (patch (cornerAt s (other v i))) ∧
  avoidsWings s (edge (other v j) i) q

/-- The extended corner patch uses the extra point at distance 1.028
from the central coordinate plane. -/
def extended (s : View) (v : Vertex) (j : Direction) :=
  convexHull ℝ (insert (probe s v j (66 / 125)) (patch (cornerAt s v)))

/-- Four single-cube implications for the propagation of fifth points and
the exclusions involving a second face centre. -/
structure Propagation : Prop where
  four : FourPoint
  near (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) :
    i ≠ j → faceCase s v i j q → avoidsWings s (edge v j) q → fifth s v i ∈ q.closedTile
  far (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) :
    i ≠ j → faceCase s v i j q → fifth s (other v i) j ∉ q.closedTile →
    ¬Disjoint q.closedTile (convexHull ℝ (insert (fifth s v i) (patch (cornerAt s v))))
  eff (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) :
    let u := other v i
    i ≠ j → q.closedTile ⊆ container 3 → mids q = {edgeAt s (edge v i)} →
    (light q).card = 2 → onFace q (faceAt s (side v (third i j))) →
    avoidsWings s (edge v j) q →
    ¬onFace q (faceAt s (side v i)) ∧
      (Disjoint q.closedTile
        (convexHull ℝ {midpoint s (edge u j), facePoint (faceAt s (side u i))}) →
        ¬onFace q (faceAt s (side (other v j) j)))

/-- The remaining geometry for the case with five tiles missing the edge midpoints. -/
structure FiveGeometry : Prop extends RoleGeometry, Propagation where
  cross (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) :
    i ≠ j → tip s v i q → Large s v i q →
    Disjoint q.closedTile (extended s (other v i) j) → beyond s v (third i j) ∈ q.closedTile

namespace Owners

variable {P : Room} {D : Diagram P false} (O : Owners D)

theorem perpendicular {v i j} (hij : i ≠ j)
    (a : O.assignedTo (edge v i) (side v (third i j)))
    (near : O.truth (directed (edge v j)))
    (far : O.truth (directed (edge (other v i) j))) : False := by
  have hf : ∀ v i j, i ≠ j → incident (edge v j) (side v (third i j)) ∧
      incident (edge (other v i) j) (side v (third i j)) := by
    unfold incident
    decide +kernel
  obtain ⟨hn, hd⟩ := hf v i j hij
  have hne : ∀ u, edge v i ≠ edge u j := fun u he => hij ((edges_distinct _ _ _ _).mp he).1
  obtain ⟨p, hp, h | h⟩ := a.2.2 v i j hij rfl rfl
  · exact Set.disjoint_left.mp (O.apart (hne _)) hp ((O.directed_wings near).segments_subset hn h)
  · exact Set.disjoint_left.mp (O.apart (hne _)) hp ((O.directed_wings far).segments_subset hd h)

theorem misses {v : Vertex} (hn : ¬D.free v) (e : Edge) (i : Direction) :
    location D.view (.inr (v, i)) ∉ (O.tile e).closedTile :=
  fun h => hn (D.toSlots.free_of_shift (O.active e) (i := permute D.view i) h)

theorem relay [Orientation.Cover] (four : FourPoint) {v i j} (hij : i ≠ j)
    (ha : O.assignedTo (edge v i) (side v (third i j))) (hv : ¬D.free v)
    (hu : ¬D.free (other v i) ∨ ∃ l, l ≠ i ∧ O.aims (other v i) l)
    (ho : O.guards (other v j) i) (hf : O.guards (other v i) j)
    (hr : O.guards (other (other v i) j) j) : O.guards v i := by
  have hne (u : Vertex) (l : Direction) (hl : l ≠ i) : edge v i ≠ edge u l :=
    fun he => hl ((edges_distinct _ _ _ _).mp he).1.symm
  have hw : ∃ l, l ≠ i ∧
      location D.view (.inr (other v i, l)) ∉ (O.tile (edge v i)).closedTile := by
    rcases hu with hu | ⟨l, hl, ha⟩
    · exact ⟨j, hij.symm, O.misses hu _ _⟩
    · exact ⟨l, hl, fun hp => Set.disjoint_left.mp (O.apart (hne _ l hl)) hp ha.1.1⟩
  have hop : ∀ v i j, i ≠ j → edge v i ≠ edge (other v j) i := by decide +kernel
  rcases four _ D.view v i j hij (P.inside _) (O.only _) ha (O.misses hv _ _) hw with
    he | he | he | he
  · exact he
  · exact (Set.disjoint_left.mp (O.apart (hop v i j hij)) he ho).elim
  · exact (Set.disjoint_left.mp (O.apart (hne (other v i) j hij.symm)) he hf).elim
  · exact (Set.disjoint_left.mp (O.apart (hne (other (other v i) j) j hij.symm)) he hr).elim

end Owners
end SquarePacking.CubePacking.Seventeen
