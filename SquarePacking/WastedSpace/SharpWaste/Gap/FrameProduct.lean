module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ColumnPhase
public import SquarePacking.WastedSpace.SharpWaste.Gap.Averaging
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Replacing both vertical characters without changing the sampling law -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

/-- In the high frame the original horizontal coordinate is cX - pY.
The intrinsic coordinate from the left of the tile is X - X₀. -/
def horizontalPhase (c p X Y : ℝ) (Q : UnitSquare) :=
  gridPhase (c * X - p * Y - (X - (foot Q).1))

private theorem recover_x (c p X Y : ℝ) (Q : UnitSquare) :
    mode p Y * (gridPhase ((1 - c) * X) * horizontalPhase c p X Y Q) = xPhase Q := by
  rw [mode,horizontalPhase,← gridPhase_add,← gridPhase_add,xPhase]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] {q : ι → UnitSquare} {H : Finset ι}
    {a b j k v l u : ℝ} {β : ℝ → ℂ} {bl br tl tr : ι}

def frameCost (q : ι → UnitSquare) (H : Finset ι) (v a b j k : ℝ) :=
  let Q := Icc a b ×ˢ Icc j k
  4 * Real.pi * edgeLength q a b j k +
    (2 * Real.pi) ^ 2 * ((volume (frameHoles q Q)).toReal + 64 * v ^ 2 * (lowTiles q H Q).card)

/-- The oscillatory factor involves just the sampled heights and the
other factor just the columns. The only horizontal error is on the
left edge. The reference phase is fixed for the whole column. -/
theorem CleanFrame.product (f : CleanFrame q H a b j k)
    (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (bottomLeft : (a, j) ∈ (q bl).openTile) (bottomRight : (b, j) ∈ (q br).openTile)
    (topLeft : (a, k) ∈ (q tl).openTile) (topRight : (b, k) ∈ (q tr).openTile)
    (control : ColumnControl q H l u β)
    (left : CleanColumn q H l u a) (right : CleanColumn q H l u b)
    (inside : j ∈ Icc l u) (c p : ℝ) :
    ‖β b - β a‖ * ‖mode p k - mode p j‖ ≤ frameCost q H v a b j k +
      2 * (columnLoss q l u b + columnLoss q l u a +
        ‖horizontalPhase c p a j (q bl) - horizontalPhase c p a k (q tl)‖) := by
  let g := fun y => mode p y * (gridPhase ((1 - c) * a) * horizontalPhase c p a j (q bl))
  have ng (y) : ‖g y‖ = 1 := by simp [g,horizontalPhase,norm_gridPhase]
  have same : ‖g k - g j‖ = ‖mode p k - mode p j‖ := by
    unfold g
    rw [← sub_mul,norm_mul,norm_mul,horizontalPhase,norm_gridPhase,norm_gridPhase,
      one_mul,mul_one]
  have err : ‖g k - xPhase (q tl)‖ =
      ‖horizontalPhase c p a j (q bl) - horizontalPhase c p a k (q tl)‖ := by
    rw [← recover_x c p a k (q tl)]
    unfold g
    rw [← mul_sub,← mul_sub,norm_mul,norm_mode,one_mul,norm_mul,norm_gridPhase,one_mul]
  have test := replace_phases (g j) (g k) (β a) (β b) (xPhase (q bl)) (xPhase (q tl))
    (yPhase (q bl)) (yPhase (q br)) (ng j) (ng k) (norm_gridPhase _) (norm_gridPhase _)
  rw [same,err,show g j = xPhase (q bl) from recover_x c p a j (q bl),sub_self,norm_zero,
    add_zero,norm_sub_rev (β b) (yPhase (q br)),mul_comm] at test
  exact test.trans (add_le_add (f.estimate low bottomLeft bottomRight topLeft topRight)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (control.2.2 b right j inside br bottomRight)
      (control.2.2 a left j inside bl bottomLeft)) le_rfl) (by norm_num)))

end SquarePacking.WastedSpace.SharpWaste.Gap
