module

public import SquarePacking.CubePacking.Sixteen.Incidence
public import SquarePacking.CubePacking.Seventeen.Bridge

/-! # The repeated owner and its triangle on the common face

The strict packing may be translated before assigning marks. The labels for
faces and vertices agree with the earlier proof. Its edges are numbered by
axis, whereas the sixteen-cube checkers number them by endpoint.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen

open Seventeen (View Vertex Edge Face)

def edgeLabel : Fin 12 → Edge :=
  ![Seventeen.edge 0 0, Seventeen.edge 0 1, Seventeen.edge 0 2,
    Seventeen.edge 1 1, Seventeen.edge 1 2, Seventeen.edge 2 0,
    Seventeen.edge 2 2, Seventeen.edge 3 2, Seventeen.edge 4 0,
    Seventeen.edge 4 1, Seventeen.edge 5 1, Seventeen.edge 6 0]

theorem endpoint_labels (e : Fin 12) :
    endpoints[e.val]! = ((Seventeen.base (edgeLabel e)).val,
      (Seventeen.other (Seventeen.base (edgeLabel e)) (Seventeen.along (edgeLabel e))).val) := by
  decide +revert +kernel

abbrev Tiles := Fin 16 → UnitCube

/-- Data supplied by the preceding midpoint and face-ownership arguments.
The signed view puts the two edges sharing a tile at 7 and 10. -/
structure Owners (q : Tiles) where
  view : View
  clearance : ∃ δ > (0 : ℝ), ∀ i, (q i).closedTile ⊆ Set.Icc (fun _ => δ) (fun _ => 3 - δ)
  apart : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile
  generic : ∀ i (p : Point3), (∀ j, ∃ z : ℤ, p j = (z : ℝ) / 1000) →
    p ∈ (q i).closedTile → p ∈ (q i).openTile
  mid : Fin 12 → Fin 16
  face : Face → Fin 16
  mid_hit : ∀ e, Seventeen.midpoint view (edgeLabel e) ∈ (q (mid e)).closedTile
  face_hit : ∀ f, Seventeen.location view (.inl f) ∈ (q (face f)).closedTile
  same : ∀ e g, mid e = mid g ↔ e = g ∨ (e = 7 ∧ g = 10) ∨ (e = 10 ∧ g = 7)
  atMostOneFace : ∀ i j, face i = mid 7 → face j = mid 7 → i = j

/-- The predecessor reduction includes the common translation to generic position. -/
def OwnerReduction : Prop := ∀ {x : ℝ} (p : Packing (Fin 16) x), 0 ≤ x → x < 3 →
  (Pairwise fun i j => Disjoint (p.tile i).closedTile (p.tile j).closedTile) →
  ∃ t : Point3, Nonempty (Owners fun i => { p.tile i with center := (p.tile i).center + t })

/-- Under a putative off-face placement, D contains exactly these two
midpoints and one face centre. The width tests use these eighteen constraints. -/
structure ThreeMarks (s : View) (tile : UnitCube) (f : Face) : Prop where
  first : Seventeen.midpoint s (edgeLabel 7) ∈ tile.closedTile
  second : Seventeen.midpoint s (edgeLabel 10) ∈ tile.closedTile
  centre : Seventeen.location s (.inl f) ∈ tile.closedTile
  others : ∀ e, e ≠ 7 → e ≠ 10 → Seventeen.midpoint s (edgeLabel e) ∉ tile.closedTile
  otherFaces : ∀ g, g ≠ f → Seventeen.location s (.inl g) ∉ tile.closedTile

theorem Owners.contained {q} (o : Owners q) (i : Fin 16) : (q i).closedTile ⊆ container 3 := by
  obtain ⟨δ, positive, inner⟩ := o.clearance
  intro p hp
  obtain ⟨lo, hi⟩ := inner i hp
  exact ⟨fun j => positive.le.trans (lo j), fun j => (hi j).trans (sub_le_self _ positive.le)⟩

private theorem Owners.unique {q} (o : Owners q) {p : Point3} {i j : Fin 16}
    (h : p ∈ (q i).closedTile) (g : p ∈ (q j).closedTile) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (o.apart ne) h g

theorem Owners.face_mem {q} (o : Owners q) (i : Fin 16) (f : Face) :
    Seventeen.location o.view (.inl f) ∈ (q i).closedTile ↔ i = o.face f :=
  ⟨fun hit => o.unique hit (o.face_hit f), fun eq => eq ▸ o.face_hit f⟩

theorem Owners.midpoint_mem {q} (o : Owners q) (i : Fin 16) (e : Fin 12) :
    Seventeen.midpoint o.view (edgeLabel e) ∈ (q i).closedTile ↔ i = o.mid e :=
  ⟨fun hit => o.unique hit (o.mid_hit e), fun eq => eq ▸ o.mid_hit e⟩

theorem Owners.threeMarks {q} (o : Owners q) {f} (hf : o.face f = o.mid 7) :
    ThreeMarks o.view (q (o.mid 7)) f := by
  have same := (o.same 10 7).2 (by decide)
  refine ⟨o.mid_hit 7, same ▸ o.mid_hit 10, hf ▸ o.face_hit f, ?_, ?_⟩
  · intro e h7 h10 hit
    rcases (o.same e 7).mp (o.unique (o.mid_hit e) hit) with he | he | he
    · exact h7 he
    · exact h7 he.1
    · exact h10 he.1
  · intro g ne hit
    exact ne (o.atMostOneFace _ _ (o.unique (o.face_hit g) hit) hf)

/-- The two full rectangles at a directed edge, now forbidden to D. -/
def missedWings (s : View) (e : Fin 12) (d : UnitCube) : Prop :=
  ∀ f, Seventeen.incident (edgeLabel e) f → ∀ t r : ℝ, |t| ≤ 1 / 5 →
    r ∈ Set.Icc (0 : ℝ) (1 / 10) → Seventeen.edgeOffset s (edgeLabel e) f t r ∉ d.closedTile

/-- The three positive-side tests in off.py. Exchanging y and z sends
vertex 3 to 5 and sends edges 5,11,3 to 8,11,4. -/
def sideExclusions (s : View) (d : UnitCube) (swap : Bool) : Prop :=
  let v : Vertex := if swap then 5 else 3
  let i : Seventeen.Direction := if swap then 2 else 1
  let e : Fin 12 := if swap then 8 else 5
  let t : Fin 12 := if swap then 4 else 3
  Disjoint d.closedTile (Seventeen.patch (Seventeen.cornerAt s 7)) ∧
    ((Disjoint d.closedTile (Seventeen.patch (Seventeen.cornerAt s v)) ∧
        (missedWings s e d ∨ missedWings s 11 d)) ∨
      (missedWings s e d ∧ missedWings s 11 d ∧ missedWings s t d ∧
        Seventeen.location s (.inr (v, i)) ∉ d.closedTile))

structure FaceTests : Prop where
  /-- Charging the two side faces and the half-wing exclusion rule out zero centres. -/
  hasFace : ∀ {q} (o : Owners q), ∃ f, o.face f = o.mid 7
  /-- Single-tile tests on the three negative faces (two calls up to symmetry). -/
  negative : ∀ (s : View) (d : UnitCube) (f : Face), f.val % 2 = 0 →
    d.closedTile ⊆ container 3 → ¬ThreeMarks s d f
  /-- Face counting and disjointness supply the extra forbidden patches and rectangles. -/
  sideRoles : ∀ {q} (o : Owners q) (swap : Bool), o.face (if swap then 5 else 3) = o.mid 7 →
    sideExclusions o.view (q (o.mid 7)) swap
  /-- The last three width tests, after normalizing the putative face to x+. -/
  sideWidth : ∀ (s : View) (d : UnitCube) (swap : Bool), d.closedTile ⊆ container 3 →
    ThreeMarks s d (if swap then 5 else 3) → ¬sideExclusions s d swap

theorem Owners.commonFace {q} (o : Owners q) (h : FaceTests) : o.face 1 = o.mid 7 := by
  obtain ⟨f, hf⟩ := h.hasFace o
  have hodd := fun he => h.negative _ _ _ he (o.contained _) (o.threeMarks hf)
  have other (b : Bool) (hb : o.face (if b then 5 else 3) = o.mid 7) : False :=
    h.sideWidth _ _ b (o.contained _) (o.threeMarks hb) (h.sideRoles o b hb)
  fin_cases f <;> first | exact hf | exact (hodd (by decide)).elim |
    exact (other false hf).elim | exact (other true hf).elim

def Owners.triangle {q} (o : Owners q) : Set Point3 :=
  convexHull ℝ {Seventeen.midpoint o.view (edgeLabel 7), Seventeen.midpoint o.view (edgeLabel 10),
    Seventeen.location o.view (.inl 1)}

theorem Owners.triangle_subset {q} (o : Owners q) (h : FaceTests) :
    o.triangle ⊆ (q (o.mid 7)).closedTile := by
  apply convexHull_min _ (Seventeen.convex_tile _)
  have same := (o.same 10 7).2 (by decide)
  exact Set.insert_subset (o.mid_hit 7) (Set.pair_subset_iff.mpr
    ⟨same ▸ o.mid_hit 10, o.commonFace h ▸ o.face_hit 1⟩)

end SquarePacking.CubePacking.Sixteen
