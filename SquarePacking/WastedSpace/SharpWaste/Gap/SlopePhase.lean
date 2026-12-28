module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Windows
public import SquarePacking.WastedSpace.SharpWaste.Gap.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Computing the phase rate directly from the smoothed slope -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- Using the secant of the smoothed slope leaves a single field to
differentiate. At a tile slope it gives the exact secant correction. -/
def slopePhase (γ v : ℝ) := sin γ * v - (√(1 + v ^ 2) - 1)

theorem slope_secant {θ : ℝ} (pc : 0 < cos θ) : √(1 + tan θ ^ 2) = 1 / cos θ := by
  have eq : 1 + tan θ ^ 2 = (1 / cos θ) ^ 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  rw [eq,sqrt_sq (by positivity)]

theorem slope_high {γ : ℝ} (pc : 0 < cos γ) :
    slopePhase γ (tan γ) = 1 - cos γ := by
  rw [slopePhase,slope_secant pc,high_speed γ pc.ne']

theorem slope_root (v : ℝ) : 1 ≤ √(1 + v ^ 2) :=
  one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg v))

theorem slope_close (v w : ℝ) :
    |√(1 + v ^ 2) - √(1 + w ^ 2)| ≤ |v - w| := by
  let x := √(1 + v ^ 2)
  let y := √(1 + w ^ 2)
  have xv : |v| ≤ x := by
    unfold x
    exact (le_sqrt (abs_nonneg _) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
  have yw : |w| ≤ y := by
    unfold y
    exact (le_sqrt (abs_nonneg _) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
  have eq : (x - y) * (x + y) = (v - w) * (v + w) := by
    unfold x y
    linarith only [sq_sqrt (by positivity : 0 ≤ 1 + v ^ 2),
      sq_sqrt (by positivity : 0 ≤ 1 + w ^ 2)]
  have pos : 0 < x + y := by unfold x y; positivity
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_of_pos pos,← abs_mul,eq,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add xv yw)) (abs_nonneg _)

theorem slope_lipschitz (γ v w : ℝ) :
    |slopePhase γ v - slopePhase γ w| ≤ 2 * |v - w| := by
  rw [slopePhase,slopePhase,show sin γ * v - (√(1 + v ^ 2) - 1) -
      (sin γ * w - (√(1 + w ^ 2) - 1)) =
      sin γ * (v - w) - (√(1 + v ^ 2) - √(1 + w ^ 2)) by ring,two_mul]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) (slope_close ..)

theorem slope_derivative (γ v : ℝ) :
    HasDerivAt (slopePhase γ) (sin γ - v / √(1 + v ^ 2)) v := by
  have d := (((hasDerivAt_id' v).pow 2).const_add 1).sqrt (by change 1 + v ^ 2 ≠ 0; positivity)
  convert ((hasDerivAt_id' v).const_mul (sin γ)).sub (d.sub_const 1) using 1
  · rfl
  simp only [Pi.pow_apply,mul_one,Nat.cast_ofNat]
  field_simp
  ring

theorem slope_derivative_le (γ v : ℝ) :
    |sin γ - v / √(1 + v ^ 2)| ≤ |γ| + |v| := by
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < √(1 + v ^ 2))]
  exact add_le_add abs_sin_le_abs (div_le_self (abs_nonneg _) (slope_root v))

theorem slope_size (γ v : ℝ) : |slopePhase γ v| ≤ (|γ| + |v|) * |v| := by
  have up : √(1 + v ^ 2) ≤ 1 + v ^ 2 := by
    nlinarith [slope_root v,sq_sqrt (by positivity : 0 ≤ 1 + v ^ 2)]
  unfold slopePhase
  apply (abs_sub ..).trans
  rw [add_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (slope_root v)),← sq,sq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg _))
    (by linarith)

theorem slope_regular (γ : ℝ) : ContDiff ℝ 1 (slopePhase γ) := by
  have h : ContDiff ℝ 1 (fun v : ℝ => √(1 + v ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by change 1 + x ^ 2 ≠ 0; positivity)
  exact (contDiff_const.mul contDiff_id).sub (h.sub contDiff_const)

end SquarePacking.WastedSpace.SharpWaste.Gap
