module

public import SquarePacking.CubePacking.SideThree.Patch.Cover
public import SquarePacking.CubePacking.SideThree.Patch.Oblique
public import SquarePacking.CubePacking.SideThree.Patch.Triangle

/-! # The full corner patch of an outer tile missing every midpoint -/

public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

variable [Patch.Oblique.Certificate] [Patch.Triangle.Cover]

/-- A corner tile covers all three squares, even without assuming that it
contains the three shifted marks. -/
theorem patch_subset {q : UnitCube} {v : Vertex} (hq : q.closedTile ⊆ container 3)
    (hn : mids q = ∅) (h : cornerRegion q v) : patch v ⊆ q.closedTile :=
  Patch.cover Patch.oblique Patch.triangle hq hn h

theorem cornerPatch : CornerPatch :=
  fun _ _ hq hn h _ => patch_subset hq hn h

end SquarePacking.CubePacking.Seventeen
