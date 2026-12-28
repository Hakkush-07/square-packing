module

public import SquarePacking.WastedSpace.SharpWaste.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical costs for both errors of the comparison field

The transverse derivative bounds the excess over the tilt on an
arbitrary section. The same hole density pays for interpolation
over a slab, without a width factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {w : ℝ → ℝ} {d M : ℝ} {v : Point → ℝ} {s : ℝ}

theorem section_excess {f G : Point → ℝ} (cf : ContDiff ℝ 1 f)
    (cg : Continuous G) (dom : ∀ p, |f p| ≤ G p) (hw : SectionWeight w d M)
    {a b : ℝ} (ab : a ≤ b) (room : a + d ≤ b) (K σ τ t : ℝ) :
    let L := weightedMean w d M (fun x => f (a + x, t))
    let V := comparison K σ τ |L - σ|
    (∫ y in Icc a b, max (V - G (y, t)) 0) ≤
      2 * (b - a) * ∫ y in Icc a b, |transverseDerivative f (y, t)| := by
  intro L V
  let I := ∫ y in Icc a b, |transverseDerivative f (y, t)|
  have nn : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have avg : |L - f (a, t)| ≤ I := hw.error
    (cf.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const))
    fun x h => section_variation (y := a + x) cf t ⟨by linarith [h.1], by linarith [h.2]⟩
  have cv : Continuous (fun y => max (V - G (y, t)) 0) :=
    (continuous_const.sub (cg.comp (continuous_id'.prodMk continuous_const))).max continuous_const
  refine (setIntegral_mono_on cv.integrableOn_Icc
    (integrableOn_const (C := 2 * I) measure_Icc_lt_top.ne) measurableSet_Icc ?_).trans_eq ?_
  · intro y hy
    have h : |f (y, t) - f (a, t)| ≤ I := section_variation cf t hy
    have low := (abs_sub_abs_le_abs_sub L (f (a, t))).trans avg
    rw [abs_sub_comm] at h
    have upper : V ≤ |L| := comparison_upper K σ τ L
    exact max_le (by linarith [dom (y, t), (abs_sub_abs_le_abs_sub _ _).trans h]) (by positivity)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ab)]
  unfold I
  ring

theorem comparison_cost :
    ∃ A > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ {w d M}, SectionWeight w d M →
      ∀ K σ τ : ℝ, let f := signedField tile δ
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      (∀ {a b : ℝ}, a ≤ b → a + d ≤ b → ∀ t : ℝ,
        let L := weightedMean w d M (fun x => f (a + x, t))
        let V := comparison K σ τ |L - σ|
        (∫ y in Icc a b, max (V - ‖capField tile δ (y, t)‖) 0) ≤
          2 * (b - a) * (A * ∫ y in Icc a b, windowDensity tile (y, t))) ∧
      ∀ {s a b l r : ℝ} (F : TransverseFlow v s), a ≤ b →
      (∀ t ∈ Icc l r, F.position t a + d ≤ F.position t b) →
      l < r → r - l ≤ 1 → ∀ {J : ℝ}, 0 ≤ J →
      (∀ t ∈ Icc l r, F.position t b - F.position t a ≤ J * M) →
      let P := fun t => |wallMean F a w d M f t - σ|
      let V := comparison K σ τ
      (∫ t in Icc l r, (F.position t b - F.position t a) *
        |V (interpolate P l r t) - V (P t)|) ≤
          J * (A * Restart.swept F (windowDensity tile) a b l r) := by
  obtain ⟨A, pa, grad⟩ := field_gradients
  refine ⟨A, pa, ?_⟩
  intro ι tile hd δ hp hs w d M hw K σ τ f v
  have cf : ContDiff ℝ 1 f := (contDiff_signedField tile hd hp).of_le (by simp)
  have cw : Continuous (windowDensity tile) := continuous_hole_charge _ 200
  have g (p) : ‖fderiv ℝ f p‖ ≤ A * windowDensity tile p :=
    (grad tile hd hp hs p).1.trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pa.le)
  obtain ⟨cm, cv, bound⟩ := field_regular hd hp hs
  constructor
  · intro a b ab room t
    apply (section_excess cf cm.norm (fun p => Complex.abs_re_le_norm (capField tile δ p))
      hw ab room K σ τ t).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sub_nonneg.mpr ab))
    rw [← integral_const_mul]
    have ct : Continuous (fun y => |transverseDerivative f (y, t)|) :=
      ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
    apply integral_mono ct.integrableOn_Icc
      ((cw.comp (continuous_id'.prodMk continuous_const)).integrableOn_Icc.const_mul _)
    intro u
    have h := (fderiv ℝ f (u, t)).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
    exact h.trans (g _)
  intro s a b l r F ab room lr short J nj ratio
  have speed (p) : ‖v p‖ ≤ 1 := by
    have h := (bound p).2.trans (by linarith [Real.pi_le_four] : 2 * δ ≤ 1)
    simpa [v, TransportDirection.sectionVelocity] using h
  rw [← swept_multiple]
  exact interpolation_cost F cv.continuous.neg speed cf (continuous_const.mul cw) g hw ab room
    lr short nj ratio K σ τ

end SquarePacking.WastedSpace.SharpWaste
