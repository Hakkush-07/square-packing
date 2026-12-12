module

public import SquarePacking.CubePacking.Seventeen.Patch.Cover
public import SquarePacking.CubePacking.Seventeen.Patch.Oblique
public import SquarePacking.CubePacking.Seventeen.Patch.Triangle

/-! # The full corner patch of an outer tile missing every midpoint -/

public section
namespace SquarePacking.CubePacking.Seventeen

/-- A corner tile covers all three squares, even without assuming that it
contains the three shifted marks. -/
theorem patch_subset {q : UnitCube} {v : Vertex} (hq : q.closedTile ⊆ container 3)
    (hn : mids q = ∅) (h : cornerRegion q v) : patch v ⊆ q.closedTile :=
  Patch.cover Patch.oblique Patch.triangle hq hn h

theorem cornerPatch : CornerPatch :=
  fun _ _ hq hn h _ => patch_subset hq hn h

end SquarePacking.CubePacking.Seventeen
