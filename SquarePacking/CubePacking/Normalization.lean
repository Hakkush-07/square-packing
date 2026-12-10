module

public import SquarePacking.CubePacking.Basic
public import SquarePacking.HypercubePacking.Separation

/-! # Separating the closed cubes in a strict packing -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking

/-- Expanding the locations of the centres, while keeping the unit side length, makes
the closed cubes disjoint. Each point of the resulting closed cube pulls back into
the original open cube under inverse dilation. -/
theorem Packing.exists_closed_disjoint {ι : Type*} {x y : ℝ} (P : Packing ι x)
    (hx : 0 ≤ x) (hxy : x < y) :
    ∃ x' : ℝ, 0 ≤ x' ∧ x' < y ∧ ∃ P' : Packing ι x',
      Pairwise fun i j => Disjoint (P'.tile i).closedTile (P'.tile j).closedTile :=
  HypercubePacking.Packing.exists_closed_disjoint P hx hxy

end SquarePacking.CubePacking
