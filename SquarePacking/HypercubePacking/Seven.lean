module

public import SquarePacking.HypercubePacking.Seven.AllocationCover
public import SquarePacking.HypercubePacking.Seven.SimplexCover
public import SquarePacking.HypercubePacking.Seven.Columns
public import SquarePacking.HypercubePacking.Seven.Center

/-! # Two unit hypercubes through dimension seven

The two bounded subdivision problems are the explicit inputs checked by
the C++ programs in `verification/external/dimension-seven`. Lean proves the
estimates on entire cells and the geometric consequences of these inputs.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking

theorem Seven.small_of_covers (allocation : Seven.AllocationCover) (simplex : Seven.SimplexCover) :
    Seven.SmallCase :=
  Seven.small_of_tests (Seven.allocation_of_cover allocation) (Seven.simplex_of_cover simplex)

/-- Every closed unit cube in the side-two box contains the box centre. -/
theorem UnitCube.center_mem_of_dimension_le_seven
    (allocation : Seven.AllocationCover) (simplex : Seven.SimplexCover)
    {d : ℕ} (hd : d ≤ 7) (q : UnitCube d) (hq : q.closedTile ⊆ container d 2) :
    (fun _ => 1) ∈ q.closedTile :=
  Seven.center_mem (Seven.small_of_covers allocation simplex) hd q hq

/-- The grid construction is optimal for all counts from two through the full grid. -/
theorem minimumSide_two_of_dimension_le_seven
    (allocation : Seven.AllocationCover) (simplex : Seven.SimplexCover)
    {d n : ℕ} [NeZero d] (hd : d ≤ 7) (hn : 2 ≤ n) (hn' : n ≤ 2 ^ d) :
    minimumSide d n = 2 :=
  Seven.minimumSide_eq_two (Seven.small_of_covers allocation simplex) hd hn hn'

/-- The dimension-seven endpoint. Both external checks remain explicit hypotheses. -/
theorem minimumSide_seven_two (allocation : Seven.AllocationCover) (simplex : Seven.SimplexCover) :
    minimumSide 7 2 = 2 :=
  minimumSide_two_of_dimension_le_seven allocation simplex (by decide) le_rfl (by decide)

end SquarePacking.HypercubePacking
