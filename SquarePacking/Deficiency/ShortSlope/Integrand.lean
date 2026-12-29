module

public import SquarePacking.Deficiency.ShortSlope.Average
public import SquarePacking.Deficiency.ShortSlope.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The derivative integral on one upper chord

The mean value theorem compares the derivative at the physical sample
with a difference over one nominal unit. Its oscillation error is
multiplied by the height displacement. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {D M L N R B t : ℝ} {w : ℝ → ℝ} {Z : ℝ → ℂ} {c : ℂ}

def density (w : ℝ → ℝ) (c : ℂ) (t : ℝ) (Z : ℝ → ℂ) (z : ℝ) :=
  -deriv w z * project c (Z z - gridPhase t)

theorem Trace.project_le (T : Trace Z) (hc : ‖c‖ ≤ 1) (t z : ℝ) :
    |project c (Z z - gridPhase t)| ≤ 2 :=
  (project_bound ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (T.dist t z))

theorem density_int (W : Kernel w D M L N) (T : Trace Z) (hc : ‖c‖ ≤ 1) (t : ℝ) :
    Integrable (density w c t Z) := by
  have meas : Measurable (fun z => project c (Z z - gridPhase t)) :=
    (Complex.continuous_im.measurable.comp
      (measurable_const.mul (T.meas.sub measurable_const))).div_const _
  exact W.int_deriv.neg.mul_bdd meas.aestronglyMeasurable
    (ae_of_all _ fun z => T.project_le hc t z)

theorem density_le (W : Kernel w D M L N) (T : Trace Z) (hc : ‖c‖ ≤ 1) (t z : ℝ) :
    |density w c t Z z| ≤ 2 * L := by
  rw [density, abs_mul, abs_neg, mul_comm]
  exact mul_le_mul (T.project_le hc t z) (W.bound_deriv z) (abs_nonneg _) (by norm_num)

theorem density_error (W : Kernel w D M L N) (hc : ‖c‖ ≤ 1)
    (near : ‖c - gridPhase t‖ ≤ 48 * R * B) (tiny : B ≤ 1 / 64)
    {x z Y θ : ℝ} (hz : |z - x| ≤ 3) (hy : |Y - (t + 1 / 2)| ≤ B)
    (chord : ‖Z z - gridPhase (Y - 1 / 2)‖ ≤ 8 * θ) :
    |density w c t Z z - (w x - w (x + 1)) * (Y - (t + 1 / 2))| ≤
      8 * L * θ + (L * ((384 * R + 64) * B ^ 2) + N * B) := by
  let r := Y - (t + 1 / 2)
  have eq : Y - 1 / 2 = t + r := by unfold r; ring
  rw [eq] at chord
  have est := projected_error t tiny hy hc near chord
  let v := project c (Z z - gridPhase t)
  have decomp : density w c t Z z - (w x - w (x + 1)) * r =
      -deriv w z * (v - r) + (-deriv w z - (w x - w (x + 1))) * r := by
    unfold density v
    ring
  rw [decomp]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_neg, abs_mul]
  exact (add_le_add (mul_le_mul (W.bound_deriv z) est (abs_nonneg _) W.nonneg)
    (mul_le_mul (W.increment hz) hy (abs_nonneg _) W.nn)).trans_eq (by ring)

end SquarePacking.Deficiency.ShortSlope
