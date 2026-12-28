module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GapUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual faces in section coordinates

The tilt in this file is the absolute value of the signed
section angle. The untrimmed affine extension is evaluated
only at transverse distances at most one half.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def face (q : UnitSquare) (e x : ℝ) :=
  q.center.2 + e / Real.cos q.angle + (x - q.center.1) * Real.tan q.angle

theorem continuous_face (q : UnitSquare) (e : ℝ) : Continuous (face q e) := by
  unfold face
  fun_prop

variable {q : UnitSquare} {η e x y : ℝ}

theorem face_cos (hs : η ≤ 1 / 10) (tilt : |q.angle| ≤ η / 64) :
    1 / 2 ≤ Real.cos q.angle := by
  have h := Real.abs_cos_sub_cos_le q.angle 0
  rw [Real.cos_zero, sub_zero] at h
  linarith [abs_le.mp h]

theorem face_coord (q : UnitSquare) (x y : ℝ) :
    (q.coord (x, y)).2 = Real.cos q.angle * (y - q.center.2) -
      (x - q.center.1) * Real.sin q.angle := by
  simp only [UnitSquare.coord]
  ring

theorem face_normal (hs : η ≤ 1 / 10) (tilt : |q.angle| ≤ η / 64) (e x y : ℝ) :
    (q.coord (x, y)).2 - e = Real.cos q.angle * (y - face q e x) := by
  have pc : Real.cos q.angle ≠ 0 := by linarith [face_cos hs tilt]
  rw [face_coord, face, Real.tan_eq_sin_div_cos]
  field_simp
  ring

theorem face_error (hs : η ≤ 1 / 10) (tilt : |q.angle| ≤ η / 64) (he : |e| ≤ 1 / 2)
    (hx : |x - q.center.1| ≤ 1 / 2) :
    |face q e x - q.center.2 - e| ≤ 2 * |q.angle| := by
  have cs := face_cos hs tilt
  have pc : 0 < Real.cos q.angle := by linarith
  have eq : Real.cos q.angle * (face q e x - q.center.2 - e) =
      e * (1 - Real.cos q.angle) + (x - q.center.1) * Real.sin q.angle := by
    rw [face, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have c : |1 - Real.cos q.angle| ≤ |q.angle| := by
    simpa using Real.abs_cos_sub_cos_le 0 q.angle
  apply (mul_le_mul_iff_of_pos_left pc).mp
  rw [← abs_of_pos pc, ← abs_mul, eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_pos pc]
  linarith only [mul_le_mul he c (abs_nonneg _) (by norm_num),
    mul_le_mul hx (Real.abs_sin_le_abs (x := q.angle)) (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right cs (abs_nonneg q.angle)]

theorem face_tangent (pe : 0 < η) (tilt : |q.angle| ≤ η / 64)
    (hx : |x - q.center.1| ≤ 1 / 2 - η) (hy : |y - q.center.2| ≤ 1) :
    |(q.coord (x, y)).1| < 1 / 2 := by
  apply (abs_add_le ..).trans_lt
  rw [abs_mul, abs_mul]
  have h := (Real.abs_sin_le_abs (x := q.angle)).trans tilt
  linarith only [pe, hx, mul_le_of_le_one_right (abs_nonneg (x - q.center.1))
    (Real.abs_cos_le_one q.angle), mul_le_mul hy h (abs_nonneg _) zero_le_one]

end SquarePacking.WastedSpace.SharpWaste.Charging
