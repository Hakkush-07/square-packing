module

public import SquarePacking.CubePacking.TwentyTwo.Cover
public import SquarePacking.CubePacking.SideThree.Bounds
public import SquarePacking.Piercing.Finite

/-! # Twenty-two unit cubes require a cube of side three -/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking

/-- A packing in any strictly smaller box has at most twenty-one unit cubes. -/
theorem card_le_twenty_one_of_side_lt_three {ι : Type*} [Fintype ι] {x : ℝ}
    (P : Packing ι x) (hx : 0 ≤ x) (hlt : x < 3) : Fintype.card ι ≤ 21 := by
  rw [← TwentyTwo.card_marks]
  exact Piercing.card_le_of_piercing P hx hlt TwentyTwo.point TwentyTwo.twenty_one_point_lemma

/-- Five deletions from the three-by-three-by-three grid still require side three. -/
theorem minimumSide_twenty_two : minimumSide 22 = 3 := by
  apply SideThree.of_no_packing (by decide)
  intro x P hx hlt
  have h := card_le_twenty_one_of_side_lt_three P hx hlt
  simp at h

end SquarePacking.CubePacking
