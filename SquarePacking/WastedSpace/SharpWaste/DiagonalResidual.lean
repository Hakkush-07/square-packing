module

public import SquarePacking.WastedSpace.SharpWaste.TilePhaseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local remainder of the diagonal identity

The same coefficient bounds the error in each unit of gap area and
the two angular moments on a tile. It depends only on the scaled radius.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

def diagonalResidual (a b : ℝ → ℂ) (F G : Point → ℂ) (p : Point) : ℂ :=
  phaseTest a b p (F p) (G p) - weightedMode a b p

def diagonalCost (R e : ℝ) : ℝ :=
  8 * Real.pi + 24 + 64 * weightBound R e ^ 2

theorem diagonalCost_pos (R e : ℝ) : 0 < diagonalCost R e := by
  unfold diagonalCost
  positivity

variable {R e : ℝ} {a b : ℝ → ℂ} {F G : Point → ℂ}

theorem continuous_weightedMode (ha : DiagonalTest R e a) (hb : DiagonalTest R e b) :
    Continuous (weightedMode a b) :=
  (continuous_diagonalWeight ha hb).mul (continuous_planeMode ..)

theorem diagonalResidual_outside (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    {p : Point} (hp : p ∉ box 0 R) :
    diagonalResidual a b F G p = 0 := by
  rw [diagonalResidual, phaseTest_outside ha hb hp, weightedMode_outside ha hb hp, sub_zero]

theorem diagonalResidual_le (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (hr : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1) (p : Point) :
    ‖diagonalResidual a b F G p‖ ≤ diagonalCost R e := by
  apply (norm_sub_le ..).trans
  rw [weightedMode, norm_mul, norm_planeMode, mul_one]
  apply (add_le_add (phaseTest_le ha hb p (hf p) (hg p)) (norm_diagonalWeight ha hb hr p)).trans
  unfold diagonalCost
  nlinarith [sq_nonneg (weightBound R e), Real.pi_pos]

theorem integrable_diagonalResidual (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1) :
    Integrable (diagonalResidual a b F G) := by
  have hk := compact_box 0 R
  have hi : IntegrableOn (diagonalResidual a b F G) (box 0 R) :=
    (integrableOn_phaseTest ha hb mf mg hf hg hk.measure_ne_top).sub
      ((continuous_weightedMode ha hb).continuousOn.integrableOn_compact hk)
  have eq : (box 0 R).indicator (diagonalResidual a b F G) = diagonalResidual a b F G := by
    funext p
    by_cases hp : p ∈ box 0 R
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, diagonalResidual_outside ha hb hp]
  exact eq ▸ hi.integrable_indicator hk.measurableSet

/-- Cost of restoring the true tile and both true phases on it. -/
theorem tile_diagonal_residual (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (hr : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1) (q : UnitSquare)
    (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1)
    (inside : ∀ p ∈ q.openTile, F p = q.swapAxes.verticalPhase p.swap ∧ G p = q.verticalPhase p) :
    ‖∫ p in q.openTile, diagonalResidual a b F G p‖ ≤
      diagonalCost R e * (e * |q.angle| + q.angle ^ 2) := by
  have ip := integrableOn_phaseTest ha hb mf mg hf hg (by simp : volume q.openTile ≠ ⊤)
  have iw : IntegrableOn (weightedMode a b) q.openTile :=
    ((continuous_weightedMode ha hb).continuousOn.integrableOn_compact
      q.isCompact_closedTile).mono_set q.openTile_subset_closedTile
  have cmp := diagonal_tile_comparison q (continuous_diagonalWeight ha hb)
    (by positivity : 0 ≤ 2 * weightBound R e ^ 2 * e)
    (fun _ hp => diagonalWeight_diff ha hb hr he hp)
  rw [norm_sub_rev] at cmp
  unfold diagonalResidual
  rw [integral_sub ip iw]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ p in parallelBox q, weightedMode a b p) _).trans
  apply (add_le_add (tile_phase_comparison ha hb q mf mg hf hg inside) cmp).trans
  have lin := mul_le_mul_of_nonneg_right (pow_le_of_le_one he he' (by decide : 2 ≠ 0))
    (show 0 ≤ (8 * Real.pi + 24) * |q.angle| by positivity)
  have sq := mul_le_mul_of_nonneg_right (norm_diagonalWeight ha hb hr q.center)
    (sq_nonneg q.angle)
  unfold diagonalCost
  linarith only [lin, sq, show 0 ≤ (8 * Real.pi + 24) * q.angle ^ 2 by positivity,
    show 0 ≤ weightBound R e ^ 2 * e * |q.angle| by positivity]

end SquarePacking.WastedSpace.SharpWaste
