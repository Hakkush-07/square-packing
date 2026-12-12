module

public import SquarePacking.CubePacking.Seventeen.Patch.Window

/-! # The seven vertices of the three corner squares

The vertex shared by all three faces and its three neighbours follow from
the inner box, the disk, and the sharp chord estimate. The other three
vertices can be reduced to one oblique section and one triangle test.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

/-- Two adjacent missed midpoints, with small centre coordinates z ≤ y. -/
def TriangleTest : Prop :=
  ∀ (R : Mat) (x y z : ℝ), Window R x y z → 1 / 2 ≤ x → z ≤ y → y < 1 / 2 →
    Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40)

/-- The segment from the missed z midpoint to the opposite vertex of the patch. -/
def ObliqueTest : Prop :=
  ∀ (R : Mat) (x y z : ℝ), Window R x y z → 1 / 2 ≤ x → 1 / 2 ≤ y → z < 1 / 2 →
    Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40)

namespace Window
variable {R : Mat} {x y z : ℝ} (h : Window R x y z)
include h

theorem base_high (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    Inside R (x - 1 / 2) (y - 1 / 2) (z - 1 / 2) := by
  have a := half_offset h.frame (by linarith) h.wallX
  have b := half_offset h.frame (by linarith) h.wallY
  rcases le_total (1 / 2) z with hz | hz
  · exact inside_inner h.frame a b (half_offset h.frame (by linarith) h.wallZ)
  exact boxZ h.frame a b (by rw [abs_le]; constructor <;> linarith only [hz, h.lowZ])

theorem base : Inside R (x - 1 / 2) (y - 1 / 2) (z - 1 / 2) := by
  rcases h.range with ⟨hx, hy, hz⟩ | ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
  · exact inside_inner h.frame (half_offset h.frame hx h.wallX) (half_offset h.frame hy h.wallY)
      (half_offset h.frame hz h.wallZ)
  · exact h.base_high hx hy
  · exact inside_yz.mp (h.yz_swap.base_high hx hz)
  · exact inside_xy.mp (inside_yz.mp (h.xy_swap.yz_swap.base_high hy hz))

theorem single_high (hx : 1 / 2 ≤ x) (hy : y ≤ 1 / 2) (hz : 1 / 2 ≤ z) :
    Inside R (x - 1 / 2) (y - 1 / 2) (z - 31 / 40) := by
  apply inside_disk_393 h.frame (half_offset h.frame (by linarith) h.wallX)
  linarith only [upper_offset h.frame hz h.wallZ, sq_within (x := y - 1 / 2) (r := 1 / 5)
    (by linarith only [h.lowY]) (by linarith)]

theorem single : Inside R (x - 1 / 2) (y - 1 / 2) (z - 31 / 40) := by
  by_cases ht : 37 / 100 ≤ x ∧ 37 / 100 ≤ y
  · have a := half_offset h.frame ht.1 h.wallX
    have b := half_offset h.frame ht.2 h.wallY
    rcases le_total z (31 / 40) with hz | hz
    · exact (sharp_chord_hits h.frame a b (by linarith only [h.lowZ]) hz
        (by linarith only [sharp_bounds.1])).resolve_left h.missZ
    exact inside_inner h.frame a b (by rw [abs_le]; constructor <;>
      linarith only [hz, h.wallZ, h.frame.margin_nonneg 2])
  rcases h.range with ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
  · exact (ht ⟨hx, hy⟩).elim
  · exact (ht ⟨by linarith, by linarith⟩).elim
  · exact h.single_high hx (le_of_not_gt fun e => ht ⟨by linarith, by linarith⟩) hz
  · exact inside_xy.mp (h.xy_swap.single_high hy
      (le_of_not_gt fun e => ht ⟨by linarith, by linarith⟩) hz)

theorem small_pair (hy : y < 1 / 2) (hz : z < 1 / 2) :
    1 / 2 ≤ x ∧ 37 / 100 ≤ y ∧ 37 / 100 ≤ z := by
  have hx : 1 / 2 ≤ x := by rcases h.large with hx | hy' | hz' <;> linarith
  rcases h.range with ⟨_, a, b⟩ | ⟨_, a⟩ | ⟨_, b⟩ | ⟨_, b⟩
  · exact ⟨hx, a, b⟩
  all_goals linarith

theorem mixed (hx : x < 1 / 2) (hy : 1 / 2 ≤ y) (hz : z < 1 / 2) :
    Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40) := by
  obtain ⟨_, a, b⟩ := h.xy_swap.small_pair hx hz
  have hu := sq_within (x := x - 1 / 2) (r := 13 / 100) (by linarith) (by linarith)
  apply inside_ball h.frame
  rcases le_total (11 / 20) y with h₁ | h₁
  · have hv := sq_within (x := y - 31 / 40) (r := 9 / 40) (by linarith)
      (by linarith only [h.wallY, (margin_bounds h.frame 1).2])
    linarith only [hu, hv, sq_within (x := z - 31 / 40) (r := 81 / 200)
      (by linarith) (by linarith)]
  have hl : 9 / 20 ≤ z := by
    by_contra! he
    apply h.missZ
    apply inside_ball h.frame
    linarith only [hu, sq_within (x := y - 1 / 2) (r := 1 / 20) (by linarith) (by linarith),
      sq_within (x := z) (r := 9 / 20) (by linarith) he.le]
  linarith only [hu, upper_offset h.frame hy h.wallY,
    sq_within (x := z - 31 / 40) (r := 13 / 40) (by linarith) (by linarith)]

theorem pair_ordered (ob : ObliqueTest) (tr : TriangleTest) (hs : z ≤ y) :
    Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40) := by
  rcases lt_or_ge z (1 / 2) with hz | hz
  · rcases lt_or_ge y (1 / 2) with hy | hy
    · exact tr R x y z h (h.small_pair hy hz).1 hs hy
    rcases lt_or_ge x (1 / 2) with hx | hx
    · exact h.mixed hx hy hz
    exact ob R x y z h hx hy hz
  have hv := upper_offset h.frame (hz.trans hs) h.wallY
  have hw := upper_offset h.frame hz h.wallZ
  rcases le_total (1 / 2) x with hx | hx
  · exact inside_disk_393 h.frame (half_offset h.frame (by linarith) h.wallX) (by linarith)
  apply inside_ball h.frame
  linarith only [hv, hw, sq_within (x := x - 1 / 2) (r := 1 / 5)
    (by linarith only [h.lowX]) (by linarith)]

theorem pair (ob : ObliqueTest) (tr : TriangleTest) :
    Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40) := by
  rcases le_total z y with hs | hs
  · exact h.pair_ordered ob tr hs
  · exact inside_yz.mp (h.yz_swap.pair_ordered ob tr hs)

end Window

end SquarePacking.CubePacking.Seventeen.Patch
