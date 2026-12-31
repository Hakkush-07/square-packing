module

public import SquarePacking.SquareCovering.Rigidity.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform derivative bounds for the scaled test -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

private def stretch (s a : ℝ) (z : Point) (F : Point → ℂ) (p : Point) :=
  a • F (s • (p - z))

private theorem deriv_stretch {F : Point → ℂ} (h : Differentiable ℝ F)
    (s a : ℝ) (z v : Point) :
    directional v (stretch s a z F) = stretch s (a * s) z (directional v F) := by
  funext p
  have t := (((h (s • (p - z))).hasFDerivAt.comp p
    (((hasFDerivAt_id p).sub_const z).const_smul s)).const_smul a)
  unfold directional stretch
  have eq : fderiv ℝ (fun x : Point => a • F (s • (x - z))) p =
      a • (fderiv ℝ F (s • (p - z))).comp (s • (1 : Point →L[ℝ] Point)) := t.fderiv
  rw [eq]
  simp [smul_smul]

private theorem deriv_cont {F : Point → ℂ} (h : ContDiff ℝ 2 F) (v : Point) :
    ContDiff ℝ 1 (directional v F) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem deriv_support {F : Point → ℂ} (h : HasCompactSupport F) (v : Point) :
    HasCompactSupport (directional v F) :=
  (h.fderiv ℝ).mono fun p hp he => hp (by rw [directional, he]; rfl)

private theorem fixed_bounds {F : Point → ℂ} (ct : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    ∃ C : ℝ, 1 ≤ C ∧ TestBounds F C 1 := by
  let X := directional (1, 0)
  let Y := directional (0, 1)
  have dx : ContDiff ℝ 1 (X F) := deriv_cont ct _
  have dy : ContDiff ℝ 1 (Y F) := deriv_cont ct _
  have fx : HasCompactSupport (X F) := deriv_support hc _
  have fy : HasCompactSupport (Y F) := deriv_support hc _
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous ct.continuous
  obtain ⟨b, hb⟩ := fx.exists_bound_of_continuous dx.continuous
  obtain ⟨c, h₁⟩ := fy.exists_bound_of_continuous dy.continuous
  have cont {G : Point → ℂ} (h : ContDiff ℝ 1 G) (v : Point) : Continuous (directional v G) :=
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨d, hd⟩ := (deriv_support fx (1, 0)).exists_bound_of_continuous (cont dx _)
  obtain ⟨e, he⟩ := (deriv_support fx (0, 1)).exists_bound_of_continuous (cont dx _)
  obtain ⟨f, hf⟩ := (deriv_support fy (0, 1)).exists_bound_of_continuous (cont dy _)
  let C := max 1 (max (max a b) (max (max c d) (max e f)))
  refine ⟨C, le_max_left .., ct, fun p => (ha p).trans ?_, fun p => (hb p).trans ?_,
    fun p => (h₁ p).trans ?_, fun p => (hd p).trans ?_, fun p => (he p).trans ?_,
    fun p => (hf p).trans ?_⟩ <;> simp [C, le_max_iff]

private theorem stretch_bounds {F : Point → ℂ} {C : ℝ} (h : TestBounds F C 1)
    {s : ℝ} (hs : 0 ≤ s) (z : Point) :
    TestBounds (stretch s (s ^ 2) z F) (C * s ^ 2) s := by
  have ct : ContDiff ℝ 2 (fun p : Point => s • (p - z)) := by fun_prop
  have a (p : Point) : ‖stretch s (s ^ 2) z F p‖ ≤ C * s ^ 2 := by
    rw [stretch, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (h.height _) (sq_nonneg _)
  have d (v : Point) (e : ∀ x, ‖directional v F x‖ ≤ C * 1) (p : Point) :
      ‖directional v (stretch s (s ^ 2) z F) p‖ ≤ C * s ^ 2 * s := by
    rw [deriv_stretch (h.smooth.differentiable (by norm_num)), stretch,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (e _) (by positivity : 0 ≤ s ^ 2 * s)).trans_eq (by ring)
  have dd (u v : Point) (e : ∀ x, ‖directional u (directional v F) x‖ ≤ C * 1 ^ 2)
      (p : Point) :
      ‖directional u (directional v (stretch s (s ^ 2) z F)) p‖ ≤ C * s ^ 2 * s ^ 2 := by
    rw [deriv_stretch (h.smooth.differentiable (by norm_num)),
      deriv_stretch ((deriv_cont h.smooth v).differentiable one_ne_zero),
      stretch, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (e _)
      (by positivity : 0 ≤ s ^ 2 * s * s)).trans_eq (by ring)
  exact ⟨(h.smooth.comp ct).const_smul _, a, d _ h.dx, d _ h.dy,
    dd _ _ h.dxx, dd _ _ h.dxy, dd _ _ h.dyy⟩

theorem kernel_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (z : Point),
      TestBounds (fun p => (kernel m z p : ℂ)) (C * (m : ℝ)⁻¹ ^ 2) (m : ℝ)⁻¹ := by
  let F := fun p => (base p : ℂ)
  have ct : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp (base_smooth.of_le (by simp))
  have cp : HasCompactSupport F := base_compact.mono fun p hp e => hp (by simp [F, e])
  obtain ⟨C, hc, b⟩ := fixed_bounds ct cp
  refine ⟨C, hc, fun m z => ?_⟩
  have eq : (fun p => (kernel m z p : ℂ)) = stretch (m : ℝ)⁻¹ ((m : ℝ)⁻¹ ^ 2) z F := by
    ext p
    simp [kernel, stretch, rescaleField, F, Complex.real_smul]
  rw [eq]
  exact stretch_bounds b (by positivity) z

end Rigidity

end SquarePacking.SquareCovering
