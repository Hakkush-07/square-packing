module

public import SquarePacking.Piercing.Planar.Periodic.Graph.Selected
public import SquarePacking.Piercing.Planar.Periodic.Graph.Embedded

/-! # Euler's inequality for every induced square

Use one vertex per selected orbit and one upward lexicographic orientation
per edge. When the endpoints are in the square, either the incident
third vertex lies outside it, or the whole triangle has a representative
in the selected list. The signed ray count bounds the dimension of the
space of balanced edge flows without a connectivity assumption.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar.PeriodFaces

open HypercubePacking

variable {P : PeriodicCover 2} (D : PeriodFaces P) {q : UnitCube 2}

/-- The representative of a selected face in the test square. -/
def facePoint (i : D.HitFace q) : Point 2 :=
  bary (liftSite P q (D.v i.val 0)) (liftSite P q (D.v i.val 1)) (liftSite P q (D.v i.val 2))

private theorem facePoint_at (i : D.HitFace q) (j : Fin 3) :
    D.facePoint i = bary (liftSite P q (D.v i.val j))
      (liftSite P q (D.v i.val (j+1))) (liftSite P q (D.v i.val (j+2))) := by
  fin_cases j
  · rfl
  · exact bary_cycle _ _ _
  · exact (bary_cycle _ _ _).symm

theorem facePoint_complete (hw : Wide P) {x y z : Point 2} (f : DTriangle P x y z)
    (hx : x ∈ q.closedTile) (hy : y ∈ q.closedTile) (hz : z ∈ q.closedTile) :
    ∃ i : D.HitFace q, D.facePoint i = bary x y z := by
  obtain ⟨i,j,u,rfl,rfl⟩ := D.complete f
  obtain rfl := ((D.atEdge i j).shift u).unique f
  have hit (k : Fin 3) : D.v i k + u.val ∈ q.closedTile := by
    rcases (show ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 by decide) j k with
        rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  let a : D.HitFace q := ⟨i,fun k => selected_iff_add.mpr ⟨u,hit k⟩⟩
  refine ⟨a, ?_⟩
  rw [D.facePoint_at a j]
  dsimp only [a]
  rw [liftSite_eq hw hx, liftSite_eq hw hy, liftSite_eq hw hz]

open Classical in
theorem selected_euler (hw : Wide P) (q : UnitCube 2) :
    1 + Fintype.card (D.HitEdge q) ≤ Fintype.card (HitVertex P q) + Fintype.card (D.HitFace q) := by
  have : Nonempty (HitVertex P q) := hit_vertex_nonempty P q
  have a (e : D.HitEdge q) := lift_vertex hw (D.tri e.val).vertex e.property.1
  have b (e : D.HitEdge q) := lift_vertex hw (D.tri e.val).cycle.vertex e.property.2.1
  choose s hs using a
  choose t ht using b
  refine embedded_euler hw (convex_tile q) q.isClosed_closedTile position s t D.facePoint
    (fun v => liftSite_mem v.property) ?_ ?_ (D.facePoint_complete hw) ?_
  · intro e
    rw [hs, ht]
    exact D.lifted_lt hw e
  · intro e d h k
    rw [hs, hs] at h
    rw [ht, ht] at k
    exact D.lifted_injective hw e d h k
  · intro e
    obtain ⟨u,h,k⟩ := D.lifted hw e
    rw [hs, ht, h, k]
    exact ⟨_, (D.tri e.val).shift u⟩

/-- Every selected edge contributes at both incident faces. -/
theorem euler_bound (hw : Wide P) : D.EulerBound := by
  classical
  intro q
  dsimp only
  have h := D.selected_euler hw q
  rw [D.count_edges hw]
  have vertices : Fintype.card (HitVertex P q) =
      ∑ a : ↥P.marks, if selected P q a.val then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have faces : Fintype.card (D.HitFace q) =
      ∑ i, if ∀ j, selected P q (D.v i j) then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  rw [← vertices, ← faces]
  omega

end SquarePacking.Piercing.Planar.PeriodFaces
