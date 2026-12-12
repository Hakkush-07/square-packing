module

public import SquarePacking.Piercing.GridBounds
public import SquarePacking.Piercing.Jump.Fourteen
public import SquarePacking.Piercing.Jump.Lift
public import SquarePacking.Piercing.Jump.Necessary

/-! # Lower bounds beyond a perfect grid

Extend the eleven- and fourteen-point lower bounds by adding disjoint
unit slabs. In arbitrary dimension the packing in `Jump.Necessary`
already proves strict inequality beyond the first threshold.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

variable {m : ℕ} {L : ℝ}

private theorem extend_gap {r : ℝ} {n : ℕ} (hr : Jump.radius ≤ r)
    (lower : ∀ {B : ℝ}, 2 + r < B → n ≤ closedNumber 3 B)
    (hm : 2 ≤ m) (hl : (m : ℝ) + r < L) :
    m ^ 3 + (n - 8) + 3 * (m - 2) ≤ closedNumber 3 L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  push_cast at hl
  obtain ⟨B, hb, hu⟩ := exists_between (show 2 + r < L - k by linarith only [hl])
  have estimate := Jump.lift (B := B) (k := k) (L := L)
    (by linarith only [hr, hb]) (by linarith only [hu])
  have base := lower hb
  omega

/-- Each added layer requires three additional marks beyond the grid count. -/
theorem closedNumber_three_first_step (hm : 2 ≤ m) (hl : (m : ℝ) + 1 / Real.sqrt 2 < L) :
    m ^ 3 + 3 * (m - 1) ≤ closedNumber 3 L := by
  have h := extend_gap (r := Jump.radius) le_rfl eleven_le_closedNumber hm hl
  omega

/-- Shifting the tilted tests supplies three more marks. -/
theorem closedNumber_three_second_step (hm : 2 ≤ m) (hl : (m : ℝ) + 2 * Real.sqrt 2 / 3 < L) :
    m ^ 3 + 3 * m ≤ closedNumber 3 L := by
  have hr : Jump.radius ≤ 2 * Real.sqrt 2 / 3 := by
    linarith only [Jump.twice_radius, Jump.radius_pos]
  have h := extend_gap hr fourteen_le_closedNumber hm hl
  omega

end SquarePacking.Piercing
