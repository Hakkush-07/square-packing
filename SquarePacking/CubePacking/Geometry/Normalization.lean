module

public import SquarePacking.CubePacking.Deficiency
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

/-- The largest count strictly below a positive integer side can be
realized with disjoint closed tiles, still strictly below that side. -/
theorem exists_strict_optimum {k : ℕ} (hk : 0 < k) :
    ∃ y : ℝ, 0 ≤ y ∧ y < k ∧ ∃ Q : Packing (Fin (strictPackingNumber k)) y,
      Pairwise fun i j => Disjoint (Q.tile i).closedTile (Q.tile j).closedTile := by
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber hk)
  exact P.exists_closed_disjoint hx hxk

end SquarePacking.CubePacking
