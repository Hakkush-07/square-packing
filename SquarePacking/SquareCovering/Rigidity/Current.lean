module

public import SquarePacking.Fourier.TileFourier
public import SquarePacking.Fourier.DetectorConcentration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of a phase through a full covering tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

/- In section coordinates the second coordinate is the direction of
transport. Use `d.sectionTile q` for either physical direction. -/
namespace Current

def jump (q : UnitSquare) (p : Point) := q.verticalPhase p - gridPhase p.2

def source (q : UnitSquare) (p : Point) :=
  (1 - (Real.cos q.angle : ℂ)) * jump q p + gridPhase p.2

def integrand (q : UnitSquare) (ψ : Point → ℂ) (p : Point) :=
  jump q p * (fderiv ℝ ψ p) (secondAxis q.angle) - frequency 1 * source q p * ψ p

theorem continuous_jump (q : UnitSquare) : Continuous (jump q) := by
  have h : Continuous q.verticalLift :=
    continuous_snd.sub ((continuous_snd.comp q.continuous_coord).add continuous_const)
  exact (continuous_gridPhase.comp h).sub (continuous_gridPhase.comp continuous_snd)

theorem continuous_integrand (q : UnitSquare) {ψ : Point → ℂ} (h : ContDiff ℝ 1 ψ) :
    Continuous (integrand q ψ) := by
  have hs : Continuous (source q) := (continuous_const.mul (continuous_jump q)).add
    (continuous_gridPhase.comp continuous_snd)
  exact ((continuous_jump q).mul ((h.continuous_fderiv one_ne_zero).clm_apply
    continuous_const)).sub ((continuous_const.mul hs).mul h.continuous)

private theorem along (q : UnitSquare) (x y : ℝ) :
    HasDerivAt (fun t => q.verticalLine x t) (secondAxis q.angle) y := by
  unfold UnitSquare.verticalLine secondAxis
  convert ((hasDerivAt_const y (q.center.1 + x * Real.cos q.angle)).sub
    ((hasDerivAt_id' y).mul_const (Real.sin q.angle))).prodMk
    (((hasDerivAt_id' y).mul_const (Real.cos q.angle)).const_add
    (q.center.2 + x * Real.sin q.angle)) using 1
  simp

private theorem jump_deriv (q : UnitSquare) (x y : ℝ) :
    HasDerivAt (fun s => jump q (q.verticalLine x s))
      (-(frequency 1 * source q (q.verticalLine x y))) y := by
  have hv : HasDerivAt (fun s => (q.verticalLine x s).2) (Real.cos q.angle) y :=
    (along q x y).snd
  have ht : HasDerivAt (fun s => q.verticalLift (q.verticalLine x s))
      (Real.cos q.angle - 1) y := by
    simp only [UnitSquare.verticalLift, UnitSquare.coord_verticalLine]
    exact hv.sub ((hasDerivAt_id' y).add_const _)
  unfold source jump UnitSquare.verticalPhase
  convert (hasDerivAt_gridPhase ht).sub (hasDerivAt_gridPhase hv) using 1
  unfold frequency
  push_cast
  ring

/-- Weak current identity. The longitudinal faces give zero endpoint
values and the other two faces are parallel to the direction of
integration. Overlap and overhang impose no restrictions on this step. -/
theorem full_tile (q : UnitSquare) {ψ : Point → ℂ} (h : ContDiff ℝ 1 ψ) :
    (∫ p in q.closedTile, integrand q ψ p) = 0 := by
  have ct := continuous_integrand q h
  rw [setIntegral_congr_set q.closedTile_ae_eq_openTile, integral_openTile_frame q ct]
  have line (x : ℝ) : unitAverage (fun s => integrand q ψ (q.verticalLine x s)) = 0 := by
    let F (y : ℝ) := jump q (q.verticalLine x y) * ψ (q.verticalLine x y)
    have d (y : ℝ) : HasDerivAt F (integrand q ψ (q.verticalLine x y)) y := by
      have a := ((h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y (along q x y))
      unfold F integrand
      convert (jump_deriv q x y).mul a using 1
      · rfl
      simp only [Function.comp_apply]
      ring
    have ci := ct.comp (show Continuous (q.verticalLine x) from
      continuous_iff_continuousAt.mpr fun y => (along q x y).continuousAt)
    unfold unitAverage
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (fun s _ => d s) (ci.intervalIntegrable _ _)]
    have endpt (s : ℝ) (hs : s = -(1/2) ∨ s = 1/2) : F s = 0 := by
      have he := q.verticalPhase_on_end (q.verticalLine x s)
        (by rw [UnitSquare.coord_verticalLine]; simpa only [neg_div] using hs)
      simp [F, jump, he]
    rw [endpt _ (Or.inr rfl), endpt _ (Or.inl rfl), sub_self]
  simp [squareAverage, line, show unitAverage (fun _ => (0 : ℂ)) = 0 by simp [unitAverage]]

/-- The transported value is a convex combination even when a cutoff
suppresses a steep tile completely. -/
def value (q : UnitSquare) (w : ℝ) (p : Point) :=
  (w * Real.cos q.angle : ℝ) * jump q p + gridPhase p.2

theorem jump_le (q : UnitSquare) (p : Point) : ‖jump q p‖ ≤ 2 := by
  unfold jump UnitSquare.verticalPhase
  exact (norm_sub_le ..).trans_eq (by simp [norm_gridPhase]; norm_num)

theorem value_le {q : UnitSquare} (a : |q.angle| ≤ Real.pi / 4)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (p : Point) : ‖value q w p‖ ≤ 1 := by
  have h : 0 ≤ Real.cos q.angle :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp (a.trans (by linarith [Real.pi_pos])))
  let b := w * Real.cos q.angle
  have nn := mul_nonneg hw.1 h
  have le : b ≤ 1 := (mul_le_of_le_one_right hw.1 (Real.cos_le_one _)).trans hw.2
  have eq : value q w p = (b : ℂ) * q.verticalPhase p + ↑(1 - b) * gridPhase p.2 := by
    unfold value jump b
    push_cast
    ring
  rw [eq]
  exact (norm_add_le ..).trans_eq (by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg nn,
      Real.norm_of_nonneg (sub_nonneg.mpr le), UnitSquare.verticalPhase,
      norm_gridPhase, norm_gridPhase]; ring)

/-- Converting the transported phase to the phase at the tile center
costs only the inclination and the missing cutoff weight. -/
theorem center_error (q : UnitSquare) {p : Point} (hp : p ∈ q.closedTile)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    ‖value q w p - gridPhase (q.center.2 - 1 / 2)‖ ≤
      2 * (1 - w) + (2 + 2 * Real.pi) * |q.angle| := by
  have tilt : |1 - Real.cos q.angle| ≤ |q.angle| := by
    rw [abs_sub_comm]
    simpa only [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le q.angle 0
  have hi := mul_le_of_le_one_right hw.1 (Real.cos_le_one q.angle)
  have err : 1 - w * Real.cos q.angle ≤ 1 - w + |q.angle| := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp tilt).2 hw.1,
      mul_le_of_le_one_left (abs_nonneg q.angle) hw.2]
  have eq : value q w p - q.verticalPhase p =
      -↑(1 - w * Real.cos q.angle) * jump q p := by
    unfold value jump
    push_cast
    ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ (q.verticalPhase p) _).trans
  rw [eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg
    (sub_nonneg.mpr (hi.trans hw.2))]
  apply (add_le_add (mul_le_mul err (jump_le q p) (norm_nonneg _)
    (by linarith [hw.2, abs_nonneg q.angle]))
    ((norm_gridPhase_sub_le ..).trans (mul_le_mul_of_nonneg_left
      (q.abs_verticalLift_sub_center_le_angle hp) (by positivity)))).trans_eq
  ring

end Current

end Rigidity

end SquarePacking.SquareCovering
