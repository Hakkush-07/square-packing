module

public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for distance functions on the orientation circle

For each reference angle use its distance function, with an optional
constant offset. The same local waste constant works at every reference.
This gives both pairwise control and a signed coordinate near zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- A distance to a fixed orientation, shifted by a constant. -/
def angleWeight (α c : ℝ) (q : UnitSquare) : ℝ := orientationDist q.angle α - c

theorem abs_angleWeight_le (α : ℝ) {c : ℝ} (hc : c ∈ Icc 0 (Real.pi / 4)) (q : UnitSquare) :
    |angleWeight α c q| ≤ Real.pi / 4 := by
  have h : 0 ≤ orientationDist q.angle α := div_nonneg dist_nonneg (by norm_num)
  rw [angleWeight, abs_le]
  constructor <;> linarith [hc.1, hc.2, orientationDist_le_pi_div_four q.angle α]

theorem angleWeight_lipschitz (α c : ℝ) (a b : UnitSquare) :
    |angleWeight α c a - angleWeight α c b| ≤ orientationDist a.angle b.angle := by
  rw [angleWeight, angleWeight, sub_sub_sub_cancel_right]
  unfold orientationDist
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le ..) (by norm_num)

/-- Signed coordinate on the arc of radius π/8 about the grid. -/
theorem angleWeight_signed (q : UnitSquare) (hq : q.inclination ≤ Real.pi / 8) :
    angleWeight (-(Real.pi / 8)) (Real.pi / 8) q = q.signedAngle := by
  obtain ⟨lo, hi⟩ := abs_le.mp (q.abs_signedAngle.trans_le hq)
  let x := q.signedAngle - -(Real.pi / 8)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x ≤ Real.pi / 4 := by dsimp [x]; linarith
  have eq : ‖((4 * x : ℝ) : Real.Angle)‖ = |4 * x| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * x), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith)
  rw [abs_of_nonneg (by positivity : 0 ≤ 4 * x)] at eq
  dsimp only [x] at eq
  rw [mul_sub, Real.Angle.coe_sub] at eq
  change ‖orientation q.signedAngle - orientation (-(Real.pi / 8))‖ = _ at eq
  rw [q.orientation_signedAngle] at eq
  rw [angleWeight, orientationDist, dist_eq_norm, eq]
  ring

/-- Smooth the tile values, using the same fixed kernel as the transport library. -/
def angleAverage {ι : Type*} (tile : ι → UnitSquare) (α c : ℝ) : Point → ℝ :=
  averagedTileField tile (angleWeight α c ∘ tile)

theorem smooth_angleAverage {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (α : ℝ) {c : ℝ} (hc : c ∈ Icc 0 (Real.pi / 4)) :
    ContDiff ℝ 1 (angleAverage tile α c) :=
  (contDiff_averagedTileField tile hd _ (by positivity : 0 ≤ Real.pi / 4)
    (fun i => abs_angleWeight_le α hc (tile i))).of_le (by simp)

universe u

/-- Pointwise smoothing and derivative control with a single absolute constant. -/
theorem exists_angleAverage_bound :
    ∃ C > (0 : ℝ), ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (α : ℝ) {c : ℝ}, c ∈ Icc 0 (Real.pi / 4) → ∀ p,
      ‖fderiv ℝ (angleAverage tile α c) p‖ ≤ C * wasteAt tile p ∧
      ∀ i, p ∈ (tile i).closedTile →
        |angleAverage tile α c p - angleWeight α c (tile i)| ≤ C * wasteAt tile p := by
  obtain ⟨A, hA, geom⟩ := exists_orientationDist_le_localWaste.{u}
  obtain ⟨M, bound⟩ := (hasCompactSupport_orientationKernel.fderiv ℝ).exists_bound_of_continuous
    (contDiff_orientationKernel.continuous_fderiv (by simp))
  let B := ∫ p, ‖fderiv ℝ orientationKernel p‖
  let D := B * A + M * (Real.pi / 4)
  let H := A + orientationKernelHeight * (Real.pi / 4)
  have hm := (norm_nonneg _).trans (bound 0)
  have hh : 0 < H := by unfold H; positivity [orientationKernelHeight_pos]
  refine ⟨max D H, lt_max_of_lt_right hh, ?_⟩
  intro ι tile hd α c hc p
  let w := wasteAt tile p
  let f := angleWeight α c ∘ tile
  have hw : 0 ≤ w := wasteAt_nonneg tile p
  have hb (i) : |f i| ≤ Real.pi / 4 := abs_angleWeight_le α hc (tile i)
  have near (i j) (hi : (disk p 4 ∩ (tile i).closedTile).Nonempty)
      (hj : (disk p 4 ∩ (tile j).closedTile).Nonempty) : |f i - f j| ≤ A * w :=
    (angleWeight_lipschitz α c _ _).trans (geom ι tile hd p i j hi hj)
  constructor
  · have grad := norm_fderiv_averagedTileField_le tile hd f (by positivity) hb p
      (mul_nonneg hA.le hw) near hm bound
    apply grad.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left D H) hw)
    change B * (A * w) + M * (Real.pi / 4) * w ≤ D * w
    unfold D
    exact le_of_eq (by ring)
  · intro i hi
    have meet : (disk p 4 ∩ (tile i).closedTile).Nonempty :=
      ⟨p, Metric.mem_ball_self (by norm_num), hi⟩
    apply (averagedTileField_error_le tile hd f (by positivity) hb p
      (mul_nonneg hA.le hw) (fun j hj => near j i hj meet)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right D H) hw)
    change A * w + orientationKernelHeight * |f i| * w ≤ H * w
    unfold H
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb i) orientationKernelHeight_pos.le) hw)

end SquarePacking.WastedSpace.SharpWaste
