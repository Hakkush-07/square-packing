module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Trimmed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact midpoint quadrature on a trimmed contact

The nonnegative affine gap has integral equal to its length
times its midpoint height. Its two endpoint values give the
sharp factor of two in the slope estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def band (c w : ℝ) := Icc (c - w / 2) (c + w / 2)

def thickness (a b : UnitSquare) (x : ℝ) := face b (-(1 / 2)) x - face a (1 / 2) x

theorem thickness_affine (a b : UnitSquare) (x c : ℝ) :
    thickness a b x = thickness a b c +
      (x - c) * (Real.tan b.angle - Real.tan a.angle) := by
  unfold thickness face
  ring

theorem midpoint_area {c w : ℝ} (a b : UnitSquare) (hw : 0 ≤ w) :
    (∫ x in band c w, thickness a b x) = w * thickness a b c := by
  let m := Real.tan b.angle - Real.tan a.angle
  have eq : thickness a b = fun x => (thickness a b c - c * m) + m * x := by
    funext x
    rw [thickness_affine a b x c]
    unfold m
    ring
  have h : IntervalIntegrable (fun x : ℝ => m * x) volume (c - w / 2) (c + w / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [band, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - w / 2 ≤ c + w / 2)]
  conv_lhs => rw [eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const h, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

structure Segment (a b : UnitSquare) (η c w : ℝ) : Prop where
  length : 0 < w
  safe : ∀ x ∈ band c w, Trimmed a b η x

variable {a b : UnitSquare} {η c w : ℝ}

def stripGap (a b : UnitSquare) (c w : ℝ) :=
  regionBetween (face a (1 / 2)) (face b (-(1 / 2))) (band c w)

theorem stripGap_measurable (a b : UnitSquare) (c w : ℝ) : MeasurableSet (stripGap a b c w) :=
  measurableSet_regionBetween (continuous_face _ _).measurable
    (continuous_face _ _).measurable measurableSet_Icc

theorem Segment.area (D : Segment a b η c w) (hd : Disjoint a.openTile b.openTile) :
    volume (stripGap a b c w) = ENNReal.ofReal (w * thickness a b c) := by
  rw [stripGap, band, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (continuous_face _ _).continuousOn.integrableOn_Icc
    (continuous_face _ _).continuousOn.integrableOn_Icc measurableSet_Icc
    (fun x hx => (D.safe x hx).order hd)]
  exact congrArg ENNReal.ofReal (midpoint_area a b D.length.le)

theorem Segment.slope (D : Segment a b η c w) (hd : Disjoint a.openTile b.openTile) :
    w * |Real.tan b.angle - Real.tan a.angle| ≤ 2 * thickness a b c := by
  have h (x) (hx : x ∈ band c w) : 0 ≤ thickness a b x :=
    sub_nonneg.mpr ((D.safe x hx).order hd)
  have hw := D.length
  have lo := h (c - w / 2) ⟨le_rfl, by linarith⟩
  have hi := h (c + w / 2) ⟨by linarith, le_rfl⟩
  rw [thickness_affine a b _ c] at lo hi
  rw [← abs_of_pos hw, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Segment.nonneg (D : Segment a b η c w) (hd : Disjoint a.openTile b.openTile) :
    0 ≤ thickness a b c := sub_nonneg.mpr
  ((D.safe c ⟨by linarith [D.length], by linarith [D.length]⟩).order hd)

end SquarePacking.WastedSpace.SharpWaste.Charging
