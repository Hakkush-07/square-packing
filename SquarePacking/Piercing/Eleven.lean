module

public import SquarePacking.Piercing.Eleven.Placement
public import SquarePacking.Piercing.GridBounds

/-! # From eight points to eleven

The eight grid points suffice at 2 + 1/√2. Adding three edge midpoints
after increasing the grid spacing to 0.708 gives a matching upper bound
on the next interval. No assertion is made about its maximal extent.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

variable {L : ℝ}

theorem closedNumber_three_le_eleven : closedNumber 3 2.708 ≤ 11 :=
  (closedNumber_le_of_cover Eleven.mark Eleven.hit).trans_eq Eleven.card_label

/-- The first interval on which eleven marks are necessary and sufficient. -/
theorem closedNumber_three_eq_eleven (hl : 2 + 1 / Real.sqrt 2 < L) (hu : L ≤ 2.708) :
    closedNumber 3 L = 11 :=
  le_antisymm ((closedNumber_mono 3 hu).trans closedNumber_three_le_eleven)
    (eleven_le_closedNumber hl)

/-- Interior hits include the left endpoint. At the right endpoint the
construction only guarantees closed hits. -/
theorem interiorNumber_three_eq_eleven (hl : 2 + 1 / Real.sqrt 2 ≤ L) (hu : L < 2.708) :
    interiorNumber 3 L = 11 :=
  le_antisymm ((interiorNumber_le_closedNumber 3 (le_trans (by positivity) hl) hu).trans
    closedNumber_three_le_eleven)
    (eleven_le_interiorNumber_endpoint.trans (interiorNumber_mono 3 hl))

theorem interiorNumber_three_endpoint :
    interiorNumber 3 (2 + 1 / Real.sqrt 2) = 11 := by
  have h : Jump.radius < 0.708 :=
    (sq_lt_sq₀ Jump.radius_pos.le (by norm_num)).mp (by rw [Jump.radius_sq]; norm_num)
  apply interiorNumber_three_eq_eleven le_rfl
  change 2 + Jump.radius < 2.708
  linarith only [h]

/-- The first two jumps, with the boundary of each closed interval included. -/
theorem closedNumber_three_initial (hl : 1 ≤ L) (hu : L ≤ 2.708) :
    closedNumber 3 L = if L ≤ 2 then 1 else if L ≤ 2 + 1 / Real.sqrt 2 then 8 else 11 := by
  split_ifs with h₁ h₂
  · exact closedNumber_eq_one (.inr rfl) hl h₁
  · exact closedNumber_three_eq_eight (lt_of_not_ge h₁) h₂
  · exact closedNumber_three_eq_eleven (lt_of_not_ge h₂) hu

end SquarePacking.Piercing
