module

public import SquarePacking.WastedSpace.OrientationThreshold.Rates
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth activation for the exceptional centres

For a unit complex number z, multiplying the activated phase by z
gives −|z−1|²/4. The two minus signs cancel in the diagonal test.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Fourier TwoOrientationBelow
open scoped ComplexConjugate ContDiff

def act (z : ℂ) := ((z⁻¹ - 1) / 2)^2

theorem recover {z : ℂ} (hz : ‖z‖ = 1) :
    z * act z = -((‖z-1‖:ℂ)^2 / 4) := by
  have eq : z*conj z = 1 := by rw [Complex.mul_conj',hz];norm_num
  have inv : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right eq
  have w := Complex.mul_conj' (z-1)
  rw [map_sub,map_one] at w
  rw [act,inv,← w]
  linear_combination ((conj z - 1)/4)*eq

theorem act_norm {z : ℂ} (hz : ‖z‖ = 1) : ‖act z‖ = ‖z-1‖^2 / 4 := by
  have e := congrArg norm (recover hz)
  rw [norm_mul,hz,one_mul,norm_neg,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at e
  simpa using e

theorem one_dist {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ≤ 2 := by
  simpa [hz,one_add_one_eq_two] using norm_sub_le z 1

theorem act_le {z : ℂ} (hz : ‖z‖ = 1) : ‖act z‖ ≤ 1 ∧ ‖act z‖ ≤ ‖z-1‖ := by
  rw [act_norm hz]
  constructor <;> nlinarith [one_dist hz,norm_nonneg (z-1)]

theorem act_lip {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖act z - act w‖ ≤ ‖z-w‖ := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have nw : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  have id : z⁻¹ - w⁻¹ = (w-z)/(z*w) := by field_simp
  rw [act,act,sq_sub_sq,← sub_div,sub_sub_sub_cancel_right,id,norm_mul,norm_div,norm_div,
    norm_mul,hz,hw,norm_sub_rev w]
  have bd {t : ℂ} (ht : ‖t‖ = 1) : ‖(t⁻¹ - 1)/2‖ ≤ 1 := by
    rw [norm_div]
    have := one_dist (z := t⁻¹) (by simp [ht])
    norm_num
    linarith
  have h := (norm_add_le ((z⁻¹ - 1)/2) ((w⁻¹ - 1)/2)).trans (add_le_add (bd hz) (bd hw))
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (z-w))]

def activated (u : Point → ℝ) (p : Point) : ℂ := act (gridPhase (u p))

private theorem amp {u : Point → ℝ} (cu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => (inversePhase u z - 1)/2) :=
  ((inversePhase_smooth cu).sub contDiff_const).div_const _

theorem act_smooth {u : Point → ℝ} (cu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (activated u) := by
  unfold activated act
  simpa only [inversePhase_eq] using (amp cu).pow 2

theorem act_deriv {u : Point → ℝ} (cu : ContDiff ℝ ∞ u) (p v : Point) :
    ‖directional v (activated u) p‖ ≤ 8 * |fderiv ℝ u p v| := by
  let f := fun z => (inversePhase u z - 1)/2
  have diff : Differentiable ℝ f := (amp cu).differentiable (by simp)
  have e : activated u = fun z => f z * f z := by
    funext z
    simp only [activated,act,f,inversePhase_eq,pow_two]
  have norm : ‖f p‖ ≤ 1 := by
    rw [show f p = (inversePhase u p - 1)/2 from rfl,norm_div]
    have := one_dist (inversePhase_norm u p)
    norm_num;linarith
  have der : directional v f p = directional v (inversePhase u) p / 2 := by
    simp only [f,div_eq_mul_inv]
    rw [mul_comm (directional v (inversePhase u) p)]
    exact congrArg (fun L : Point →L[ℝ] ℂ => L v)
      (((inversePhase_smooth cu).differentiable (by simp) p).hasFDerivAt.sub_const 1
        |>.mul_const (2:ℂ)⁻¹).fderiv
  rw [e,directional_mul v p diff diff]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,der,norm_div,inversePhase_derivative (cu.differentiable (by simp))]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left norm (mul_nonneg Real.pi_pos.le (abs_nonneg
    (fderiv ℝ u p v))),mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (fderiv ℝ u p v))]

end SquarePacking.WastedSpace.OrientationThreshold
