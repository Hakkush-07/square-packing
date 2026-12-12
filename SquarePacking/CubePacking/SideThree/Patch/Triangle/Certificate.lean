module

public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Test

/-! # The corner-triangle cover

The external runner in verification/external/side-three-covers evaluates
the same tests as the geometric reduction below. The certificate remains
an explicit hypothesis. No instance is provided.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle

/-- A finite subdivision of the entire parameter box. -/
class Cover : Prop where
  covered : Covered root

/-- The external runner supplies a complete preorder trace, with no unused suffix. -/
theorem cover_of_trace {trace : List Char} (h : replay 64 root trace = some []) : Cover :=
  ⟨covered_of_replay h⟩

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
