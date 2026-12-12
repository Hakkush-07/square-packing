module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Test

/-! # Thirteen paired-chord tests

The external runner in verification/external/side-three-covers evaluates
the same tests as the geometric reduction below. The certificate remains
an explicit hypothesis. No instance is provided.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open Transverse

/-- The branch order used by the external checker. -/
def branchAt : Fin 13 → Branch
  | 0 => ⟨true, false, false, true, true⟩
  | 1 => ⟨false, false, false, true, true⟩
  | 2 => ⟨false, false, false, true, false⟩
  | 3 => ⟨false, false, false, false, true⟩
  | 4 => ⟨false, false, false, false, false⟩
  | 5 => ⟨false, true, false, true, true⟩
  | 6 => ⟨false, true, false, true, false⟩
  | 7 => ⟨false, true, false, false, true⟩
  | 8 => ⟨false, true, false, false, false⟩
  | 9 => ⟨false, false, true, true, true⟩
  | 10 => ⟨false, false, true, true, false⟩
  | 11 => ⟨false, false, true, false, true⟩
  | 12 => ⟨false, false, true, false, false⟩

/-- Every branch admits an integer separation tree on the full parameter box. -/
class Cover : Prop where
  checked (i : Fin 13) : ∃ t : Tree, check (branchAt i) t root = true

end SquarePacking.CubePacking.Seventeen.FaceTest
