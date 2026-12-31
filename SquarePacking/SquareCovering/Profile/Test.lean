module

public import SquarePacking.SquareCovering.Profile.Product
public import SquarePacking.Fourier.RealRectangle
public import SquarePacking.SquareCovering.Rigidity.DiagonalTile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The squared cutoff and the boundary of the target -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {a L M : ℝ} {g P R : Point → ℝ}

def test (P : Point → ℝ) (p : Point) : ℂ := ↑(P p ^ 2)

def signal (P : Point → ℝ) (p : Point) := (diagonal (test P) p).re

theorem Mask.smooth (h : Mask a g P R) : ContDiff ℝ 2 (test P) :=
  Complex.ofRealCLM.contDiff.comp (h.regular.pow 2)

theorem Mask.cont (h : Mask a g P R) : Continuous (diagonal (test P)) :=
  h.smooth.continuous.mul (continuous_planeMode ..)

theorem norm_test (P : Point → ℝ) (p) : ‖test P p‖ = P p ^ 2 := by
  rw [test, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

theorem Mask.unit (h : Mask a g P R) (p) : ‖test P p‖ ≤ 1 := by
  rw [norm_test]
  exact pow_le_one₀ (h.range p).1 (h.range p).2

theorem abs_signal (P : Point → ℝ) (p) : |signal P p| ≤ P p ^ 2 := by
  apply (Complex.abs_re_le_norm _).trans
  simp [Rigidity.diagonal, norm_test]

private theorem cast_D (h : ContDiff ℝ 1 P) (v : Point) :
    directional v (fun p => (P p : ℂ)) = fun p => ↑(D v P p) := by
  funext p
  have b := Complex.ofRealCLM.hasFDerivAt.comp p (h.differentiable one_ne_zero p).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ P) p v = _
  rw [b.fderiv]
  rfl

theorem Mask.dx (h : Mask a g P R) (v) :
    directional v (test P) = fun p => ↑(2 * P p * D v P p) := by
  have b : ContDiff ℝ 1 P := h.regular.of_le (by norm_num)
  rw [show test P = fun p => (↑((P*P) p) : ℂ) by ext; simp [test, sq],
    cast_D (P := P * P) (b.mul b) v, D_mul b b v]
  funext p
  simp only [Pi.add_apply, Pi.mul_apply, two_mul, add_mul]

theorem Mask.deriv (h : Mask a g P R) (v p) :
    ‖directional v (test P) p‖ = 2 * P p * ‖D v P p‖ := by
  rw [h.dx, Complex.norm_real, norm_mul, Real.norm_of_nonneg
    (mul_nonneg (by norm_num) (h.range p).1)]

theorem Mask.dd (h : Mask a g P R) (v) (hv : Axis v) (w) (hw : Axis w) (p) :
    ‖directional w (directional v (test P)) p‖ ≤ 4 * R p := by
  have b : ContDiff ℝ 1 P := h.regular.of_le (by norm_num)
  have e : ContDiff ℝ 1 (fun p => 2 * P p * D v P p) :=
    (contDiff_const.mul b).mul (diff_D h.regular v)
  have u : D w (fun p => 2 * P p * D v P p) p =
      2 * (D w P p * D v P p + P p * D w (D v P) p) := by
    have d := (diff_D h.regular v).differentiable one_ne_zero p
    have l := b.differentiable one_ne_zero p
    rw [D, fderiv_fun_mul (l.const_mul 2) d, fderiv_fun_mul (differentiableAt_const _) l]
    simp [D]
    ring
  rw [h.dx, cast_D e w, Complex.norm_real, u, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have z := norm_add_le (D w P p * D v P p) (P p * D w (D v P) p)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (h.range p).1] at z
  linarith only [z, h.square v hv p, h.square w hw p, sq_nonneg (‖D v P p‖ - ‖D w P p‖),
    mul_le_of_le_one_left (norm_nonneg (D w (D v P) p)) (h.range p).2, h.second v hv w hw p]

theorem Mask.boundary (h : Mask a g P R) (hl : 0 < L) (ha : 0 < a) (hl' : 1 ≤ a * L)
    (bd : ∀ p, R p ≤ M) (i : Integrable R) :
    -(∫ p in rect L L, signal P p) ≤ 1 + 24 * ∫ p in rect L L, R p := by
  have der (v) (hv : Axis v) (p) : ‖directional v (test P) p‖ ≤ 2 * R p / a := by
    rw [h.deriv, le_div_iff₀ ha]
    linarith only [h.first v hv p,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg (D v P p))
        (h.range p).2) ha.le]
  have mp := (h.nonneg 0).trans (bd _)
  have bg := real_rectangle_background_bound hl hl (m := 1) (n := 1) (by decide) (by decide)
    (C := fun _ => 1) contDiff_const h.smooth (by simp) h.unit
    (show 0 ≤ 2 * M / a by positivity) (fun p => (der X (.inl rfl) p).trans (by gcongr; apply bd))
  have zero (v p) : directional v (fun _ => 1) p = 0 := by simp [directional]
  simp only [Int.cast_one, abs_one, div_one, one_mul, mul_one, zero, norm_zero, zero_mul,
    zero_add, integral_zero, mul_assoc (test P _)] at bg
  have first (v) (hv : Axis v) :
      2 / L * (∫ p in rect L L, ‖directional v (test P) p‖) ≤
        4 * ∫ p in rect L L, R p := by
    have u := integral_mono_of_nonneg (μ := volume.restrict (rect L L))
      (ae_of_all _ fun p => norm_nonneg (directional v (test P) p))
      ((i.const_mul 2).div_const a).integrableOn (ae_of_all _ (der v hv))
    rw [integral_div, integral_const_mul] at u
    apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2 / L)).trans
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl'
      (show 0 ≤ ∫ p in rect L L, R p from integral_nonneg h.nonneg)]
  have second := integral_mono_of_nonneg (μ := volume.restrict (rect L L))
    (ae_of_all _ fun p => norm_nonneg (directional Y (directional X (test P)) p))
    (i.const_mul 4).integrableOn (ae_of_all _ (h.dd X (.inl rfl) Y (.inr rfl)))
  rw [integral_const_mul] at second
  have hi : IntegrableOn (Rigidity.diagonal (test P)) (rect L L) :=
    h.cont.continuousOn.integrableOn_compact
    (show IsCompact (rect L L) from isCompact_Icc.prod isCompact_Icc)
  change -(∫ p in rect L L, RCLike.re (diagonal (test P) p)) ≤ _
  rw [integral_re hi]
  apply (neg_le_abs _).trans
  apply (Complex.abs_re_le_norm _).trans
  simp only [Rigidity.diagonal, planeMode, Int.cast_one]
  apply bg.trans
  linarith only [second, first X (.inl rfl), first Y (.inr rfl)]

end SquarePacking.SquareCovering.Profile
