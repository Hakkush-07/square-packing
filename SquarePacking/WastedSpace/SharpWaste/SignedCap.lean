module

public import SquarePacking.Geometry.SignedSlope
public import SquarePacking.WastedSpace.SharpWaste.TurnKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed component of the angle cap

The inner arc uses the signed angle clipped to the interval `[-δ, δ]`.
On the remaining arc the first coordinate of the semicircle is
`δ sin(4θ)`. Only this first coordinate is needed for the energy estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

/-- First coordinate of the capped orientation, with the quarter-turn convention. -/
def signedCap (δ : ℝ) (q : UnitSquare) : ℝ :=
  if q.inclination ≤ Real.pi / 8 then max (-δ) (min q.signedAngle δ)
  else δ * Real.sin (4 * q.signedAngle)

theorem abs_signedCap_le {δ : ℝ} (hδ : 0 ≤ δ) (q : UnitSquare) :
    |signedCap δ q| ≤ δ := by
  unfold signedCap
  split
  · exact abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩
  · rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ (Real.abs_sin_le_one _)

theorem signedCap_eq {δ : ℝ} {q : UnitSquare} (hδ : δ ≤ Real.pi / 8)
    (hq : q.inclination ≤ δ) : signedCap δ q = q.signedAngle := by
  obtain ⟨a, b⟩ := abs_le.mp (q.abs_signedAngle.trans_le hq)
  simp only [signedCap, hq.trans hδ, ↓reduceIte, min_eq_left b, max_eq_right a]

theorem small_angle_distance {a b : UnitSquare}
    (ha : a.inclination ≤ Real.pi / 8) (hb : b.inclination ≤ Real.pi / 8) :
    |a.signedAngle - b.signedAngle| = orientationDist a.angle b.angle := by
  have h := abs_sub a.signedAngle b.signedAngle
  rw [a.abs_signedAngle, b.abs_signedAngle] at h
  have eq : ‖((4 * (a.signedAngle - b.signedAngle) : ℝ) : Real.Angle)‖ =
      |4 * (a.signedAngle - b.signedAngle)| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_sub,
    Real.Angle.coe_sub] at eq
  change ‖orientation a.signedAngle - orientation b.signedAngle‖ = _ at eq
  rw [a.orientation_signedAngle, b.orientation_signedAngle] at eq
  rw [orientationDist, dist_eq_norm, eq]
  ring

/-- A comparison from the inner half of the cap to any neighbouring orientation. -/
theorem signedCap_near {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (a b : UnitSquare) (hb : b.inclination ≤ δ / 2) :
    |signedCap δ a - b.signedAngle| ≤ 3 * orientationDist a.angle b.angle := by
  by_cases ha : a.inclination ≤ δ
  · rw [signedCap_eq hs ha, small_angle_distance (ha.trans hs) (by linarith)]
    unfold orientationDist
    linarith [dist_nonneg (x := orientation a.angle) (y := orientation b.angle)]
  · have h := abs_sub (signedCap δ a) b.signedAngle
    rw [b.abs_signedAngle] at h
    linarith [(abs_le.mp (abs_inclination_sub_le a b)).2, abs_signedCap_le hp.le a]

theorem integrable_angleKernel_sub (p : Point) : Integrable (fun x => angleKernel (p - x)) := by
  rw [Measure.volume_eq_prod]
  exact (contDiff_angleKernel.continuous.integrable_of_hasCompactSupport compact_angleKernel
    (μ := (volume : Measure ℝ).prod volume)).comp_sub_left p

theorem integral_angleKernel_sub (p : Point) : ∫ x, angleKernel (p - x) = 1 := by
  rw [Measure.volume_eq_prod, integral_sub_left_eq_self]
  rw [← Measure.volume_eq_prod]
  exact angleKernel_unit

/-- Signed first component, smoothed in physical coordinates. -/
def signedField {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) : Point → ℝ :=
  convolution (tileField tile (signedCap δ ∘ tile)) angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume

theorem contDiff_signedField {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i k => Disjoint (tile i).openTile (tile k).openTile) {δ : ℝ} (hp : 0 < δ) :
    ContDiff ℝ ∞ (signedField tile δ) :=
  compact_angleKernel.contDiff_convolution_right _
    (locallyIntegrable_tileField tile hd _ hp.le (fun i => abs_signedCap_le hp.le (tile i)))
    contDiff_angleKernel

end SquarePacking.WastedSpace.SharpWaste
