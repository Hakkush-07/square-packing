module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Test

/-! # Four short-segment tests

The external runner in verification/external/side-three-covers evaluates
the same tests as the geometric reduction below. The certificate remains
an explicit hypothesis. No instance is provided.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open Transverse

/-- The branch order used by the external checker. -/
def branchAt : Fin 4 → Test
  | 0 => ⟨1, false, true⟩
  | 1 => ⟨1, false, false⟩
  | 2 => ⟨2, true, false⟩
  | 3 => ⟨2, false, false⟩

/-- Every branch admits an integer separation tree on the full parameter box. -/
class Cover : Prop where
  checked (i : Fin 4) : ∃ t : Tree, check (branchAt i) t root = true

end SquarePacking.CubePacking.Seventeen.EdgeSegments
