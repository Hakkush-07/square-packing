module

public import SquarePacking.SquareCovering.Rigidity.Regular
public import SquarePacking.Fourier.TileModeEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diagonal response at a common reference angle -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

/-- Bounds at inverse length `s`. The test need not be radial. -/
structure TestBounds (ψ : Point → ℂ) (M s : ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  height : ∀ p, ‖ψ p‖ ≤ M
  dx : ∀ p, ‖directional (1, 0) ψ p‖ ≤ M * s
  dy : ∀ p, ‖directional (0, 1) ψ p‖ ≤ M * s
  dxx : ∀ p, ‖directional (1, 0) (directional (1, 0) ψ) p‖ ≤ M * s ^ 2
  dxy : ∀ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ ≤ M * s ^ 2
  dyy : ∀ p, ‖directional (0, 1) (directional (0, 1) ψ) p‖ ≤ M * s ^ 2

variable {ψ : Point → ℂ} {M s r : ℝ}

def diagonal (ψ : Point → ℂ) (p : Point) := ψ p * planeMode 1 1 p

def response (ψ : Point → ℂ) (q : UnitSquare) :=
  centerMode q 1 1 * ∫ p in q.closedTile, ψ p

theorem TestBounds.pos (h : TestBounds ψ M s) : 0 ≤ M := (norm_nonneg _).trans (h.height 0)

theorem TestBounds.diagonal_le (h : TestBounds ψ M s) (p : Point) : ‖diagonal ψ p‖ ≤ M := by
  simpa [diagonal, norm_mul] using h.height p

theorem TestBounds.response_le (h : TestBounds ψ M s) (q : UnitSquare) :
    ‖response ψ q‖ ≤ M := by
  rw [response, norm_mul, centerMode, norm_planeMode, one_mul]
  simpa [measureReal_def] using norm_setIntegral_le_of_norm_le_const
    (show volume q.closedTile < ⊤ by simp) (fun p _ => h.height p)

private theorem TestBounds.derivatives (h : TestBounds ψ M s)
    (q : UnitSquare) (p : Point) :
    tileDerivativeError 1 1 q.inclination ψ p ≤ M * (64 * q.inclination * s + 48 * s ^ 2) := by
  have a := q.inclination_nonneg
  have b := inclination_le_one q
  have le (v : ℝ) (p : 0 ≤ v) := mul_le_of_le_one_left p b
  unfold tileDerivativeError
  simp only [div_one, one_mul]
  have u := mul_le_mul_of_nonneg_left (h.dx p) (by positivity : 0 ≤ 16 * q.inclination)
  have v := mul_le_mul_of_nonneg_left (h.dy p) (by positivity : 0 ≤ 16 * q.inclination)
  have x := mul_le_mul_of_nonneg_left (le _ (norm_nonneg (directional (1, 0) ψ p)))
    (by positivity : 0 ≤ 16 * q.inclination)
  have y := mul_le_mul_of_nonneg_left (le _ (norm_nonneg (directional (0, 1) ψ p)))
    (by positivity : 0 ≤ 16 * q.inclination)
  linarith only [u, v, x, y, h.dxx p, h.dyy p, h.dxy p,
    le _ (add_nonneg (norm_nonneg (directional (1, 0) (directional (1, 0) ψ) p))
      (norm_nonneg (directional (0, 1) (directional (0, 1) ψ) p)))]

private theorem TestBounds.raw (h : TestBounds ψ M s) (hs : 0 ≤ s) (q : UnitSquare) :
    ‖(∫ p in q.closedTile, diagonal ψ p) + q.inclination ^ 2 • response ψ q‖ ≤
      M * (1100 * q.inclination ^ 3 + 64 * q.inclination * s + 48 * s ^ 2) := by
  have mt := h.pos
  have t := q.inclination_nonneg
  rcases le_or_gt q.inclination (1 / 8) with small | large
  · have h₁ := tile_mode_error_weighted q (m := 1) (n := 1) (M := 1)
      (by decide) (by decide) (by norm_num) (by norm_num) (by simpa using small) h.smooth
    norm_num only [Int.cast_one, abs_one, mul_one] at h₁
    unfold response diagonal
    simp_rw [setIntegral_congr_set q.closedTile_ae_eq_openTile]
    apply h₁.trans
    have av : (∫ p in q.openTile, ‖ψ p‖) ≤ M := by
      have e := integral_mono_of_nonneg (μ := volume.restrict q.openTile)
        (ae_of_all _ fun p => norm_nonneg (ψ p))
        (integrableOn_const (C := M) (by simp)) (ae_of_all _ fun p => h.height p)
      simpa [measureReal_def] using e
    have der := integral_mono_of_nonneg (μ := volume.restrict q.openTile)
      (ae_of_all _ (tileDerivativeError_nonneg zero_le_one zero_le_one t ψ))
      (integrableOn_const (C := M * (64 * q.inclination * s + 48 * s ^ 2)) (by simp))
      (ae_of_all _ (h.derivatives q))
    simp [measureReal_def] at der
    linarith only [der, mul_le_mul_of_nonneg_left av (by positivity : 0 ≤ 130 * q.inclination ^ 3),
      show 0 ≤ M * q.inclination ^ 3 by positivity]
  · have le : ‖∫ p in q.closedTile, diagonal ψ p‖ ≤ M := by
      simpa [measureReal_def] using norm_setIntegral_le_of_norm_le_const
        (show volume q.closedTile < ⊤ by simp) (fun p _ => h.diagonal_le p)
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have e := mul_le_of_le_one_left (norm_nonneg (response ψ q))
      (pow_le_one₀ t (inclination_le_one q) (n := 2))
    linarith only [le, e, h.response_le q,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) large.le 3) mt,
      mt, show 0 ≤ M * q.inclination * s by positivity, show 0 ≤ M * s ^ 2 by positivity]

private theorem cubic {x : ℝ} (hx : 0 ≤ x) (one : x ≤ 1) (hr : 0 ≤ r) :
    x ^ 3 ≤ 8 * r ^ 3 + 4 * (x - r) ^ 2 := by
  rcases le_or_gt x (2 * r) with small | big
  · linarith only [pow_le_pow_left₀ hx small 3, sq_nonneg (x - r)]
  · have cmp := pow_le_pow_left₀ hx (show x ≤ 2 * (x - r) by linarith only [big]) 2
    linarith only [cmp, mul_le_mul_of_nonneg_left one (sq_nonneg x),
      show 0 ≤ r ^ 3 by positivity]

/-- Replace the tilt of each tile by a common reference value. Only
the variance and the absolute first moment of the deviations remain. -/
theorem TestBounds.tile (h : TestBounds ψ M s) (hs : 0 ≤ s) (hr : 0 ≤ r) (q : UnitSquare) :
    ‖(∫ p in q.closedTile, diagonal ψ p) + r ^ 2 • response ψ q‖ ≤
      M * (4500 * (q.inclination - r) ^ 2 + 2 * r * |q.inclination - r| +
        (8800 * r ^ 3 + 64 * r * s + 80 * s ^ 2)) := by
  let x := q.inclination
  have t : 0 ≤ x := q.inclination_nonneg
  have d : |r ^ 2 - x ^ 2| ≤ 2 * r * |x - r| + (x - r) ^ 2 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hr t), abs_sub_comm r x]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (x - r)) (abs_nonneg (x - r)),
      sq_abs (x - r)]
  have cross : 64 * x * s ≤ 64 * r * s + 32 * (x - r) ^ 2 + 32 * s ^ 2 := by
    linarith only [sq_nonneg (x - r - s)]
  have eq : r ^ 2 • response ψ q = x ^ 2 • response ψ q + (r ^ 2 - x ^ 2) • response ψ q :=
    by rw [← add_smul, add_sub_cancel]
  rw [eq, ← add_assoc]
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_eq_abs]
  apply (add_le_add (h.raw hs q) (mul_le_mul d (h.response_le q) (norm_nonneg _)
    (by positivity))).trans
  rw [mul_comm _ M, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ h.pos
  change 1100 * x ^ 3 + 64 * x * s + 48 * s ^ 2 + _ ≤ _
  linarith only [cross, cubic t (inclination_le_one q) hr, sq_nonneg (x - r)]

end Rigidity

end SquarePacking.SquareCovering
