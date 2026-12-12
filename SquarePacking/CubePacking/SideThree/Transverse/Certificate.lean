module

public import SquarePacking.CubePacking.SideThree.Transverse.Test

/-! # Twelve split-corner tests

The external runner in verification/external/side-three-covers evaluates
the same tests as the geometric reduction below. The certificate remains
an explicit hypothesis. No instance is provided.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

/-- The branch order used by the external checker. -/
def branchAt : Fin 12 → Case
  | 0 => ⟨true, true, true, 1, false, 0, false, false⟩
  | 1 => ⟨true, true, true, 2, false, 0, false, false⟩
  | 2 => ⟨false, false, true, 1, false, 0, false, false⟩
  | 3 => ⟨false, false, true, 2, true, 0, false, false⟩
  | 4 => ⟨false, true, false, 1, false, 0, false, false⟩
  | 5 => ⟨false, true, false, 2, true, 0, false, false⟩
  | 6 => ⟨true, true, true, 0, true, 0, true, true⟩
  | 7 => ⟨true, true, true, 0, true, 0, false, true⟩
  | 8 => ⟨true, true, true, 0, true, 1, true, true⟩
  | 9 => ⟨true, true, true, 0, true, 1, false, true⟩
  | 10 => ⟨true, true, true, 0, true, 2, true, true⟩
  | 11 => ⟨true, true, true, 0, true, 2, false, true⟩

/-- Every branch admits an integer separation tree on the full parameter box. -/
class Cover : Prop where
  checked (i : Fin 12) : ∃ t : Tree, t.check (branchAt i) root = true

end SquarePacking.CubePacking.Seventeen.Transverse
