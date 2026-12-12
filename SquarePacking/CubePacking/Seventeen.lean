module

public import SquarePacking.CubePacking.Seventeen.Chord
public import SquarePacking.CubePacking.Seventeen.Five
public import SquarePacking.CubePacking.Seventeen.MarkCodes
public import SquarePacking.CubePacking.Seventeen.Patch

/-! # Seventeen unit cubes

The finite obstructions and the passage from the single-tile geometric statements
to the minimum-side result are proved here. The light-mark cover, slot classification
and corner patch are unconditional. Only MotionTest and FiveGeometry remain as inputs.
-/

public section
noncomputable section
namespace SquarePacking.CubePacking

open Seventeen

/-- The two local hypotheses rule out seventeen disjoint closed tiles. -/
theorem Seventeen.Room.impossible (P : Room)
    (motion : MotionTest) (five : FiveGeometry) : False := by
  have hc := P.five_of_geometry motion
  obtain ⟨D⟩ := Diagram.exists_diagram P false hc
  obtain ⟨O⟩ := Owners.exists_owners D
  exact O.reject cornerPatch motion five

/-- Conditional lower bound, with the grid giving the upper bound. -/
theorem minimumSide_seventeen_of_geometry
    (motion : MotionTest) (five : FiveGeometry) : minimumSide 17 = 3 := by
  refine le_antisymm ((minimumSide_mono (by decide : 17 ≤ 3 ^ 3)).trans_eq
    (minimumSide_cube 3)) (le_of_not_gt ?_)
  intro h
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  obtain ⟨y, _, hy, Q, hd⟩ := Packing.exists_closed_disjoint P hx hlt
  let R : Room := ⟨Q.tile, fun i => (Q.contained i).trans
    (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)), hd⟩
  exact R.impossible motion five

theorem minimumSide_eq_three_of_seventeen_le_of_geometry
    (motion : MotionTest) (five : FiveGeometry) {n : ℕ} (lo : 17 ≤ n) (hi : n ≤ 27) :
    minimumSide n = 3 :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube 3))
    ((minimumSide_seventeen_of_geometry motion five).symm.trans_le (minimumSide_mono lo))

theorem ten_le_cStar_three_of_geometry
    (motion : MotionTest) (five : FiveGeometry) : 10 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr (minimumSide_seventeen_of_geometry motion five)

end SquarePacking.CubePacking
