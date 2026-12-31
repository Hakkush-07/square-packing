module

public import SquarePacking.SquareCovering.Sharp.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse control of the capped phase integral at all times -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

private theorem across {a b u : ℝ} (ab : a ≤ b) {w g : Point → ℝ}
    (cg : ContDiff ℝ 1 g) (cw : Continuous w)
    (grad : ∀ p, ‖fderiv ℝ g p‖ ≤ K * w p) :
    |g (b, u) - g (a, u)| ≤ K * ∫ x in Icc a b, w (x, u) := by
  apply (section_variation cg u (right_mem_Icc.mpr ab)).trans
  rw [← integral_const_mul]
  have cp : Continuous (fun x : ℝ => (x, u)) := continuous_id.prodMk continuous_const
  apply integral_mono (((continuous_transverseDerivative cg).comp cp).abs.integrableOn_Icc)
    ((continuous_const.mul (cw.comp cp)).integrableOn_Icc)
  intro x
  have e := (fderiv ℝ g (x, u)).le_opNorm (1, 0)
  rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at e
  exact e.trans (grad _)

theorem source_section (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hh : 0 ≤ H) (cap : H ≤ slopeCutoffAngle)
    (d : TransportDirection) {a b : ℝ} (ab : a ≤ b) (u : ℝ) :
    |source t L δ H d (b, u) - source t L δ H d (a, u)| ≤
      (72 * kernelVariation * K * H) * ∫ x in Icc a b, density t L 12 (d.physical (x, u)) := by
  let w := density t L 12 ∘ d.physical
  let B := 9 * kernelVariation * K
  let p := d.physical (b, u)
  let q := d.physical (a, u)
  let X := ∫ x in Icc a b, w (x, u)
  have est {g : UnitSquare → ℝ} (bound : ∀ q, |g q| ≤ δ)
      (grad : ∀ z, ‖fderiv ℝ (average t L g) z‖ ≤ kernelVariation * (9 * (K * density t L 12 z))) :
      |average t L g p - average t L g q| ≤ B * X := by
    have cg : ContDiff ℝ 1 (average t L g) := (average_regular t L bound).of_le (by simp)
    apply across (u := u) ab (cg.comp d.physical.toContinuousLinearEquiv.contDiff)
      ((continuous_density t L 12).comp d.physical.continuous)
    intro z
    exact (d.norm_fderiv_physical cg.differentiable_one z).trans_le
      ((grad _).trans_eq (by dsimp [B, w]; ring))
  have j := est (abs_signedCap_le hp.le) fun z => (gradients c hl h hp hs z).1
  have k := est (cross_bound hp hs) fun z => (gradients c hl h hp hs z).2.1
  have step : |‖vector t L δ p‖ - ‖vector t L δ q‖| ≤ B * X + B * X :=
    (abs_norm_sub_norm_le ..).trans ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add j k))
  have cut (z) : |min ‖vector t L δ z‖ H| ≤ H := by
    rw [abs_of_nonneg (le_min (norm_nonneg _) hh)]
    exact min_le_right ..
  have clip := abs_min_sub_min_le_max ‖vector t L δ p‖ H ‖vector t L δ q‖ H
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at clip
  simp only [source, sub_sub_sub_cancel_right]
  apply (secant_difference (cut p) (cut q) cap).trans
  apply (mul_le_mul_of_nonneg_left (clip.trans step) (by positivity : 0 ≤ 4 * H)).trans_eq
  dsimp only [B, X, w, Function.comp_apply]
  ring

/-- Clipping is performed before the secant. The same integrable label
density controls all intervals, including ones containing high angles. -/
theorem source_variation (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hh : 0 ≤ H) (cap : H ≤ slopeCutoffAngle)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    {a b u : ℝ} (ab : a ≤ b) (anchor : s ∈ Icc l r) (hu : u ∈ Icc l r) :
    let q := sourceIntegral F u (source t L δ H d)
    |q b - q a| ≤ (72 * kernelVariation * K * H) *
      ∫ y in Icc a b, labelMass F (density t L 12 ∘ d.physical) l r y := by
  intro q
  let w := density t L 12 ∘ d.physical
  have cw := (continuous_density t L 12).comp d.physical.continuous
  have cv := (flow c hl h hp hs d).1
  have cf := source_continuous t L hp hs hh
    (by unfold slopeCutoffAngle at cap; linarith [Real.pi_le_four]) d
  have hc (y) : Continuous (fun z => source t L δ H d (F.position z y, z)) :=
    cf.comp (F.continuous_sectionPath y)
  have lr := anchor.1.trans anchor.2
  let A := 72 * kernelVariation * K * H
  have na : 0 ≤ A := by have := variation_nonneg; unfold A; positivity
  let X := fun z => ∫ x in Icc (F.position z a) (F.position z b), w (x, z)
  have cx : Continuous X := continuous_swept F cw ab
  have nx (z) : 0 ≤ X z := integral_nonneg fun _ => ENNReal.toReal_nonneg
  unfold q sourceIntegral
  rw [← intervalIntegral.integral_sub ((hc b).intervalIntegrable ..)
    ((hc a).intervalIntegrable ..), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs]
  rw [uIoc, ← integral_Icc_eq_integral_Ioc, (label_mass F cv cw a b lr).2,
    Restart.swept, intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply le_trans _ (setIntegral_mono_set (cx.integrableOn_Icc.const_mul A)
    (ae_of_all _ fun z => mul_nonneg na (nx z))
    (Eventually.of_forall (Icc_subset_Icc (le_min anchor.1 hu.1) (max_le anchor.2 hu.2))))
  exact integral_mono ((hc b).sub (hc a)).abs.integrableOn_Icc
    (cx.integrableOn_Icc.const_mul _) fun z =>
      source_section c hl h hp hs hh cap d ((F.strictMono_position z).monotone ab) z

end SquarePacking.SquareCovering.Sharp
