module

public import SquarePacking.SquareCovering.Profile.Test
public import SquarePacking.SquareCovering.Rigidity.Current.Carrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal mode with a squared weight -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


def loss (d : TransportDirection) (q : UnitSquare) := 1 - (phase d q).re

theorem loss_bounds (d : TransportDirection) (q : UnitSquare) : loss d q ∈ Icc (0 : ℝ) 2 := by
  have b := Complex.abs_re_le_norm (phase d q)
  rw [phase, norm_gridPhase, abs_le] at b
  unfold loss phase
  constructor <;> linarith

def defect (q : UnitSquare) := loss .vertical q + loss .horizontal q

theorem defect_bounds (q : UnitSquare) : defect q ∈ Icc (0 : ℝ) 4 :=
  ⟨add_nonneg (loss_bounds ..).1 (loss_bounds ..).1,
    (add_le_add (loss_bounds ..).2 (loss_bounds ..).2).trans (by norm_num)⟩

private theorem center_re (q : UnitSquare) : 1 - 2 * defect q ≤ (centerMode q 1 1).re := by
  have e : centerMode q 1 1 = phase .vertical q * phase .horizontal q := by
    simp only [centerMode, planeMode, mode, Int.cast_one, one_mul]
    rfl
  have id (z : ℂ) (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [h, Complex.normSq_apply, sq] using (Complex.sq_norm z).symm
  rw [e, Complex.mul_re]
  unfold defect loss
  have i (d) := id (phase d q) (norm_gridPhase _)
  let u := phase .vertical q
  let v := phase .horizontal q
  linarith only [i .vertical, i .horizontal, sq_nonneg (2 - u.re - v.re),
    sq_nonneg (u.im - v.im)]

variable {a : ℝ} {g P R : Point → ℝ}

private theorem Mask.error (h : Mask a g P R) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (p) :
    tileDerivativeError 1 1 x (test P) p ≤ x^2 / 4 * P p ^ 2 + 20000 * R p := by
  have young (v) (hv : Axis v) :
      32 * x * ‖directional v (test P) p‖ ≤ x^2 / 8 * P p ^ 2 + 8192 * R p := by
    rw [h.deriv]
    linarith only [sq_nonneg (x * P p - 256 * ‖D v P p‖), h.square v hv p]
  have d (v) : x * ‖directional v (test P) p‖ ≤ ‖directional v (test P) p‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hx.2
  let j (v) := ‖directional v (directional v (test P)) p‖
  have z : x * (j X + j Y) ≤ j X + j Y :=
    mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hx.2
  simp only [tileDerivativeError, div_one, mul_one]
  linarith only [mul_le_mul_of_nonneg_left (d X) hx.1, mul_le_mul_of_nonneg_left (d Y) hx.1,
    z, h.dd X (.inl rfl) X (.inl rfl) p, h.dd Y (.inr rfl) Y (.inr rfl) p,
    h.dd X (.inl rfl) Y (.inr rfl) p, young X (.inl rfl), young Y (.inr rfl), h.nonneg p]

theorem Mask.tile_signal (h : Mask a g P R) (i : Integrable R) (q : UnitSquare)
    (small : q.inclination ≤ 1 / 1000) :
    2 * (∫ p in q.closedTile, signal P p) +
      (1 - 4 * defect q) * q.inclination ^ 2 * (∫ p in q.closedTile, P p ^ 2) ≤
    40000 * ∫ p in q.closedTile, R p := by
  have x := q.inclination_nonneg
  have hp : IntegrableOn (fun p => P p ^ 2) q.closedTile :=
    (h.regular.continuous.pow 2).continuousOn.integrableOn_compact q.isCompact_closedTile
  have hi : IntegrableOn (Rigidity.diagonal (test P)) q.closedTile :=
    h.cont.continuousOn.integrableOn_compact q.isCompact_closedTile
  have ht := tile_mode_error_weighted q (m := 1) (n := 1) (M := 1)
    (by decide) (by decide) (by norm_num) (by norm_num) (by linarith only [small]) h.smooth
  simp only [Int.cast_one, abs_one, mul_one, ← setIntegral_congr_set q.closedTile_ae_eq_openTile,
    norm_test] at ht
  have re := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ht)
  rw [Complex.add_re] at re
  simp only [test, integral_complex_ofReal, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at re
  have d := integral_mono_of_nonneg (μ := volume.restrict q.closedTile)
    (ae_of_all _ (tileDerivativeError_nonneg zero_le_one zero_le_one x (test P)))
    ((hp.const_mul (q.inclination ^ 2 / 4)).add (i.integrableOn.const_mul 20000))
    (ae_of_all _ (h.error ⟨x, inclination_le_one q⟩))
  simp only [Pi.add_apply] at d
  rw [integral_add (hp.const_mul _) (i.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul] at d
  have b : 0 ≤ q.inclination ^ 2 * (∫ p in q.closedTile, P p ^ 2) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have eq : (∫ p in q.closedTile, signal P p) =
      (∫ p in q.closedTile, Rigidity.diagonal (test P) p).re :=
    integral_re hi
  rw [eq]
  unfold Rigidity.diagonal test
  linarith only [d, re, mul_le_mul_of_nonneg_right (center_re q) b,
    mul_le_mul_of_nonneg_right small b, b]

end SquarePacking.SquareCovering.Profile
