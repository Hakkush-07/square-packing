module

public import SquarePacking.CubePacking.Geometry.Normalization

/-! # Passing from a side-three obstruction to an interval of exact values -/

public section
namespace SquarePacking.CubePacking.SideThree

variable {m n : ℕ}

/-- The integer grid supplies the upper bound for the entire interval. -/
theorem interval (start : minimumSide m = 3) (lo : m ≤ n) (hi : n ≤ 27) :
    minimumSide n = 3 :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube 3))
    (start.symm.trans_le (minimumSide_mono lo))

/-- Excluding packings strictly below three suffices even if the infimum
in the definition of minimum side is not known to be attained. -/
theorem of_no_packing (hi : n ≤ 27)
    (exclude : ∀ {x : ℝ}, Packing (Fin n) x → 0 ≤ x → x < 3 → False) :
    minimumSide n = 3 := by
  refine le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube 3)) (le_of_not_gt ?_)
  intro h
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  exact exclude P hx hlt

/-- For the equality and small-surplus arguments, use separated closed tiles.
They may all be viewed in the same box of side exactly three. -/
theorem of_no_closed_family (hi : n ≤ 27)
    (exclude : ∀ Q : Fin n → UnitCube, (∀ i, (Q i).closedTile ⊆ container 3) →
      (Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile) → False) :
    minimumSide n = 3 := by
  apply of_no_packing hi
  intro x P hx hlt
  obtain ⟨y, _, hy, Q, hd⟩ := Packing.exists_closed_disjoint P hx hlt
  exact exclude Q.tile (fun i => (Q.contained i).trans
    (Set.Icc_subset_Icc le_rfl (fun _ => hy.le))) hd

end SquarePacking.CubePacking.SideThree
