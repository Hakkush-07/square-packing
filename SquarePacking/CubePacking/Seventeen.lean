module

public import SquarePacking.CubePacking.SideThree.Bounds
public import SquarePacking.CubePacking.Seventeen.Five
public import SquarePacking.CubePacking.SideThree.Patch
public import SquarePacking.CubePacking.Seventeen.Paths
public import SquarePacking.CubePacking.Seventeen.Vertices

/-! # Seventeen unit cubes

The six explicit certificate hypotheses collect the external arithmetic checks.
Lean combines their geometric consequences with MotionTest and FiveGeometry,
checks the finite obstructions and deduces the minimum side length.
-/

public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking

open Seventeen

variable [EdgeSegments.Cover] [FaceTest.Cover] [Orientation.Cover]
  [Patch.Oblique.Certificate] [Patch.Triangle.Cover] [Transverse.Cover]

/-- The local hypotheses and arithmetic checks rule out seventeen disjoint closed tiles. -/
theorem Seventeen.Room.impossible (P : Room)
    (motion : MotionTest) (five : FiveGeometry) : False := by
  have hc := P.five_of_geometry motion
  obtain ⟨D⟩ := Diagram.exists_diagram P false hc
  obtain ⟨O⟩ := Owners.exists_owners D
  exact O.reject cornerPatch motion five

/-- Conditional lower bound, with the grid giving the upper bound. -/
theorem minimumSide_seventeen_of_geometry
    (motion : MotionTest) (five : FiveGeometry) : minimumSide 17 = 3 :=
  SideThree.of_no_closed_family (by decide) fun Q inside apart =>
    Seventeen.Room.impossible ⟨Q, inside, apart⟩ motion five

theorem minimumSide_eq_three_of_seventeen_le_of_geometry
    (motion : MotionTest) (five : FiveGeometry) {n : ℕ} (lo : 17 ≤ n) (hi : n ≤ 27) :
    minimumSide n = 3 :=
  SideThree.interval (minimumSide_seventeen_of_geometry motion five) lo hi

theorem ten_le_cStar_three_of_geometry
    (motion : MotionTest) (five : FiveGeometry) : 10 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr (minimumSide_seventeen_of_geometry motion five)

/-- The four groups of normalized geometric inputs, in addition to the six certificates. -/
theorem minimumSide_seventeen_of_normalized (motion : Normalized.Motion)
    (cross : Normalized.Cross) (roles : RoleGeometry) (propagation : Propagation) :
    minimumSide 17 = 3 :=
  minimumSide_seventeen_of_geometry (Normalized.motion_of_normalized motion)
    ⟨roles, propagation, Normalized.cross_of_normalized cross⟩

/-- Splitting off the near-horizontal cases also gives the shorter cross
extension used for sixteen. Only six vertices are needed per directed edge. -/
theorem minimumSide_seventeen_of_checks (flat : PathChecks Near)
    (tilted : PathChecks (fun R => ¬Near R)) (assign : AssignmentChecks)
    (propagation : Propagation) : minimumSide 17 = 3 :=
  minimumSide_seventeen_of_normalized (paths_motion flat tilted) (paths_cross flat tilted)
    assign.roles propagation

end SquarePacking.CubePacking
