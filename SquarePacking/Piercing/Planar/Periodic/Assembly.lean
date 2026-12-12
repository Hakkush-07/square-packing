module

public import SquarePacking.Piercing.Planar.Periodic.Sorted

/-! # Assembling the periodic mesh

Transport the opposite-edge permutation, the two empty disks and the
finite Euler count from the original face table to the sorted one.
The opposite triangle may come from a neighbouring period cell.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

namespace PeriodFaces

variable {P : PeriodicCover 2} (D : PeriodFaces P) (hw : Wide P)

theorem area_turn (e : Dart P) :
    area (D.v e.1) = turn (D.tail e) (D.head e) (D.tip e) / 2 := by
  exact (area_at (D.v e.1) e.2).trans
    (congrArg (fun t : ℝ => t / 2) (abs_of_pos (D.tri e).pos))

private theorem dart_height (e : Dart P) :
    circumHeight (D.v e.1) e.2 =
      sideHeight (√(distanceSq (D.tail e) (D.head e)))
        (√(distanceSq (D.tail e) (D.tip e))) (√(distanceSq (D.head e) (D.tip e)))
        (turn (D.tail e) (D.head e) (D.tip e) / 2) := by
  rw [circumHeight_at, D.area_turn e]
  rfl

theorem back_length (e : Dart P) :
    sideLength (D.v (D.back hw e).1) (D.back hw e).2 = sideLength (D.v e.1) e.2 := by
  change √(distanceSq (D.tail (D.back hw e)) (D.head (D.back hw e))) =
    √(distanceSq (D.tail e) (D.head e))
  rw [← distanceSq_add _ _ (D.offset hw e).val, D.back_tail, D.back_head, distanceSq_comm]

/-- Translate the opposite face back to the chosen edge. Its own
counterclockwise order lists the endpoints in the reverse order. -/
private theorem back_height (e : Dart P) :
    let w := D.tip (D.back hw e) + (D.offset hw e).val
    circumHeight (D.v (D.back hw e).1) (D.back hw e).2 =
      sideHeight (√(distanceSq (D.tail e) (D.head e)))
        (√(distanceSq (D.tail e) w)) (√(distanceSq (D.head e) w))
        (turn (D.head e) (D.tail e) w / 2) := by
  let f := D.back hw e
  let u := (D.offset hw e).val
  dsimp only
  rw [D.dart_height, ← distanceSq_add (D.tail f) (D.head f) u,
    ← distanceSq_add (D.tail f) (D.tip f) u, ← distanceSq_add (D.head f) (D.tip f) u,
    ← turn_add (D.tail f) (D.head f) (D.tip f) u, D.back_head, D.back_tail,
    distanceSq_comm (D.head e) (D.tail e), sideHeight, sideHeight, add_comm (_ ^ 2)]

theorem dart_disks (e : Dart P) :
    ∃ R : Frame,
      let S := localMarks P R (midpoint (D.v e.1) e.2)
      let t := sideLength (D.v e.1) e.2
      EmptyCircumdisk S t (circumHeight (D.v e.1) e.2) ∧
      EmptyCircumdisk S t (-circumHeight (D.v (D.back hw e).1) (D.back hw e).2) := by
  dsimp only
  rw [D.dart_height e, D.back_height hw e]
  exact (D.tri e).disks (D.across hw e)

/-- The dart in the original table associated to each sorted incidence. -/
def original : Equiv.Perm (Dart P) := Equiv.prodCongrRight (fun i => edgeOrder (D.v i))

def sortedOpposite : Equiv.Perm (Dart P) :=
  D.original.trans ((D.opposite hw).trans D.original.symm)

theorem original_opposite (e : Dart P) :
    D.original (D.sortedOpposite hw e) = D.back hw (D.original e) :=
  D.original.apply_symm_apply _

private theorem sorted_length (e : Dart P) :
    sideLength (sortedFace (D.v e.1)) e.2 =
      sideLength (D.v (D.original e).1) (D.original e).2 :=
  sortedFace_length _ _

private theorem sorted_height (e : Dart P) :
    circumHeight (sortedFace (D.v e.1)) e.2 =
      circumHeight (D.v (D.original e).1) (D.original e).2 :=
  sortedFace_height _ _

private theorem sorted_midpoint (e : Dart P) :
    midpoint (sortedFace (D.v e.1)) e.2 = midpoint (D.v (D.original e).1) (D.original e).2 :=
  sortedFace_midpoint _ _

/-- Put the face table in the order expected by the triangle inequality. -/
def toMesh (ha : D.AreaBound) : Mesh P where
  n := P.marks.card
  site := P.marks.equivFin.symm.toEmbedding
  v i := sortedFace (D.v i)
  vertices i j := (D.atEdge i (vertexOrder (D.v i) j)).vertex
  ordered i := ⟨sortedFace_ordered _ (by decide), sortedFace_ordered _ (by decide)⟩
  positive i := by
    rw [sortedFace_area, D.area_turn (i, 0)]
    exact div_pos (D.tri (i, 0)).pos (by norm_num)
  area_le := by
    simp only [sortedFace_area]
    exact ha
  opp := D.sortedOpposite hw
  same e := by
    rw [D.sorted_length, D.sorted_length e, D.original_opposite, D.back_length]
  disks e := by
    dsimp only
    rw [D.sorted_midpoint e, D.sorted_length e, D.sorted_height e,
      D.sorted_height (D.sortedOpposite hw e), D.original_opposite]
    exact D.dart_disks hw (D.original e)

open Classical in
theorem toMesh_euler (ha : D.AreaBound) (he : D.EulerBound) : (D.toMesh hw ha).FiniteEuler := by
  intro q
  have sites := Equiv.sum_comp P.marks.equivFin.symm
    (fun a => if selected P q a.val then (1 : ℕ) else 0)
  refine le_trans ?_ ((he q).trans ?_)
  · exact le_of_eq (congrArg (fun n : ℕ => 2 + n) (Finset.sum_congr
      (rfl : (Finset.univ : Finset (FaceIndex P)) = Finset.univ)
      (fun i _ => sortedFace_edges (D.v i) (selected P q))))
  · refine le_of_eq (congrArg₂ (· + ·) (congrArg (fun n : ℕ => 2 * n) sites.symm)
      (congrArg (fun n : ℕ => 2 * n) ?_))
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [toMesh, sortedFace_selected]

include hw in
theorem mesh (ha : D.AreaBound) (he : D.EulerBound) : ∃ M : Mesh P, M.FiniteEuler :=
  ⟨D.toMesh hw ha, D.toMesh_euler hw ha he⟩

end PeriodFaces
end SquarePacking.Piercing.Planar
