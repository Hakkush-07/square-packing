module

public import SquarePacking.WastedSpace.SharpWaste.Charging.HeightSum
public import SquarePacking.WastedSpace.SharpWaste.TilePhaseTest
public import SquarePacking.WastedSpace.SharpWaste.ThreeShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a circle fit to one real intercept

When the unwrapped heights have range at most one quarter,
choose the tile with the smallest chord error. Every other
tile can be compared directly to that same tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem common_lift {ι : Type*} (S : Finset ι) (y : ι → ℝ) (c : ℂ)
    (span : ∀ i ∈ S, ∀ j ∈ S, |y i - y j| ≤ 1 / 4) :
    ∃ b : ℝ, 2 * (∑ i ∈ S, |y i - b|) ≤ ∑ i ∈ S, ‖gridPhase (y i) - c‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨j, hj, low⟩ := S.exists_min_image (fun i => ‖gridPhase (y i) - c‖) h
  refine ⟨y j, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have inc := small_increment (x := y j) (span i hi j hj)
  rw [add_sub_cancel] at inc
  have step := inc.trans (norm_sub_le_norm_sub_add_norm_sub _ c _)
  rw [norm_sub_rev c] at step
  linarith only [step, low i hi]

def ordinate (s : ℝ) (q : UnitSquare) := q.center.2 - 1 / 2 - q.center.1 * s

def sample (q : UnitSquare) := Icc (q.center.1 - 1 / 4) (q.center.1 + 1 / 4)

theorem sample_inside {q : UnitSquare} {x t : ℝ} (tilt : |q.angle| ≤ 1 / 640)
    (close : |q.center.2 - t| ≤ 1 / 16) (hx : x ∈ sample q) : (x, t) ∈ q.openTile := by
  have h : q.inclination ≤ 1 / 640 := by
    rw [UnitSquare.inclination_eq_orientationDist]
    exact (orientationDist_le_abs_sub _ _).trans (by rwa [sub_zero])
  exact tile_core h (abs_lt.mpr (by dsimp; constructor <;> linarith [hx.1, hx.2]))
    (by dsimp; rw [abs_sub_comm]; linarith)

theorem sample_phase {q : UnitSquare} {x t : ℝ} (hx : x ∈ sample q)
    (inside : (x, t) ∈ q.openTile) (s : ℝ) (c : ℂ) :
    ‖gridPhase (ordinate s q) - c‖ ≤ ‖q.verticalPhase (x, t) - sectionPhase c s x‖ +
      2 * Real.pi * (|q.angle| + |s| / 4) := by
  have eq : ‖gridPhase (ordinate s q) - c‖ =
      ‖gridPhase (ordinate s q + x * s) - sectionPhase c s x‖ := by
    rw [gridPhase_add, sectionPhase, ← sub_mul, norm_mul, norm_gridPhase, mul_one]
  have diff : |ordinate s q + x * s - (q.center.2 - 1 / 2)| ≤ |s| / 4 := by
    rw [show ordinate s q + x * s - (q.center.2 - 1 / 2) = (x - q.center.1) * s by
      unfold ordinate; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |x - q.center.1| ≤ 1 / 4 from
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (abs_nonneg _)).trans_eq (by ring)
  have h := (norm_gridPhase_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left diff (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have err := verticalPhase_center_le q inside
  rw [norm_sub_rev] at err
  rw [eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (q.verticalPhase (x, t)) _).trans
  linarith only [h, err, norm_sub_le_norm_sub_add_norm_sub
    (gridPhase (ordinate s q + x * s)) (gridPhase (q.center.2 - 1 / 2)) (q.verticalPhase (x, t))]

end SquarePacking.WastedSpace.SharpWaste.Charging
