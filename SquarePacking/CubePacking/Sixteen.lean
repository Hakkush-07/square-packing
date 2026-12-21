module

public import SquarePacking.CubePacking.Sixteen.Checks
public import SquarePacking.CubePacking.SideThree.Bounds

/-! # Sixteen unit cubes require side three, under explicit geometric inputs -/

public section
namespace SquarePacking.CubePacking

open Sixteen

theorem minimumSide_sixteen_of_geometry (owners : OwnerReduction) (faces : FaceTests)
    (roles : AssignmentRules) (localTests : LocalTests) : minimumSide 16 = 3 := by
  apply SideThree.of_no_packing (by decide)
  intro x p hx hlt
  obtain ⟨y, hy, hthree, p', apart⟩ := p.exists_closed_disjoint hx hlt
  obtain ⟨_, ⟨o⟩⟩ := owners p' hy hthree apart
  exact o.impossible faces roles localTests

theorem minimumSide_eq_three_of_sixteen_le_of_geometry (owners : OwnerReduction)
    (faces : FaceTests) (roles : AssignmentRules) (localTests : LocalTests)
    {n : ℕ} (lo : 16 ≤ n) (hi : n ≤ 27) : minimumSide n = 3 :=
  SideThree.interval (minimumSide_sixteen_of_geometry owners faces roles localTests) lo hi

theorem eleven_le_cStar_three_of_geometry (owners : OwnerReduction) (faces : FaceTests)
    (roles : AssignmentRules) (localTests : LocalTests) : 11 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr
    (minimumSide_sixteen_of_geometry owners faces roles localTests)

section

open Seventeen
set_option linter.concreteInstances false

variable [Orientation.Cover] [Transverse.Cover] [FaceTest.Cover]
  [Patch.Oblique.Certificate] [Patch.Triangle.Cover]

/-- The normalized path, assignment and interval checks supply the
geometric inputs. All consequences use the same separated packing. -/
theorem minimumSide_sixteen_of_checks
    (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R)) (assign : AssignmentChecks)
    (owners : OwnershipChecks) (board : BoardChecks) (rows : RowChecks) :
    minimumSide 16 = 3 := by
  obtain ⟨faces, roles⟩ := board.reduction owners flat tilted assign
  exact minimumSide_sixteen_of_geometry (owners.reduction flat tilted assign)
    faces roles rows.localTests

theorem minimumSide_eq_three_of_sixteen_le_of_checks
    (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R)) (assign : AssignmentChecks)
    (owners : OwnershipChecks) (board : BoardChecks) (rows : RowChecks)
    {n : ℕ} (lo : 16 ≤ n) (hi : n ≤ 27) : minimumSide n = 3 :=
  SideThree.interval (minimumSide_sixteen_of_checks flat tilted assign owners board rows) lo hi

theorem eleven_le_cStar_three_of_checks
    (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R)) (assign : AssignmentChecks)
    (owners : OwnershipChecks) (board : BoardChecks) (rows : RowChecks) : 11 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr
    (minimumSide_sixteen_of_checks flat tilted assign owners board rows)

end

end SquarePacking.CubePacking
