module

public import SquarePacking.WastedSpace.SharpWaste.Charging.BufferIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One anchor controls the total tilt on every section

Estimate the absolute values of both components along the
material flow before taking their sum.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem tilt_integral :
    ∃ K > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r t : ℝ} (F : TransverseFlow v t₀), t₀ ∈ Icc l r → t ∈ Icc l r →
      anchorTilt tile δ d (F.position t a) (F.position t b) t ≤
        2 * anchorTilt tile δ d a b t₀ +
          K * Restart.swept F (windowDensity tile ∘ d.physical) a b l r := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  obtain ⟨J, hj, flow⟩ := packing_flow
  refine ⟨2 * (A + J), by positivity, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r t F anchor ht
  let w := windowDensity tile ∘ d.physical
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs d
  obtain ⟨cm, _, bound⟩ := field_regular hd hp hs
  have dd : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
  have speed (p) : ‖v p‖ ≤ 1 := by
    have n := (bound (d.physical p)).2.trans dd
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using n
  have line (u : ℝ) : Continuous (fun x => d.physical (x, u)) :=
    d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
  let S := Icc (F.position t a) (F.position t b)
  have est (f : Point → ℝ) (cf : ContDiff ℝ 1 f)
      (size : ∀ p, |f p| ≤ ‖capField tile δ p‖)
      (gf : ∀ p, ‖fderiv ℝ f p‖ ≤ A * wasteAt tile p) :
      IntegrableOn (fun x => |f (d.physical (x, t))|) S ∧
      (∫ x in S, |f (d.physical (x, t))|) ≤ anchorTilt tile δ d a b t₀ +
        (A + J) * Restart.swept F w a b l r := by
    refine ⟨(cf.continuous.comp (line t)).abs.integrableOn_Icc, ?_⟩
    let g := f ∘ d.physical
    have cg : ContDiff ℝ 1 g := cf.comp d.physical.toContinuousLinearEquiv.contDiff
    have rate (p) : ‖fderiv ℝ g p‖ + |transverseDerivative v p| ≤ (A + J) * w p := by
      rw [add_mul]
      exact add_le_add ((d.norm_fderiv_physical cf.differentiable_one p).trans_le
        ((gf _).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) ha.le)))
        ((gv p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hj.le))
    have h := material_integral F cv speed cg (w := fun p => (A + J) * w p)
      (continuous_const.mul cw) (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun p => (size _).trans ((bound _).1.trans dd)) rate anchor ht a b
    rw [swept_multiple] at h
    apply h.trans
    exact add_le_add (integral_mono (cf.continuous.comp (line t₀)).abs.integrableOn_Icc
      (cm.comp (line t₀)).norm.integrableOn_Icc (fun _ => size _)) le_rfl
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans ((norm_capVector hp hs q).trans_le
      (min_le_right ..))
  obtain ⟨ix, x⟩ := est (signedField tile δ) ((contDiff_signedField tile hd hp).of_le (by simp))
    (fun p => Complex.abs_re_le_norm (capField tile δ p)) (fun p => (grad tile hd hp hs p).1)
  obtain ⟨iy, y⟩ := est (smoothComponent tile (crossCap δ))
    ((smoothComponent_regular hd hp.le cross).1.of_le (by simp))
    (fun p => Complex.abs_im_le_norm (capField tile δ p)) (fun p => (grad tile hd hp hs p).2.1)
  have le := add_le_add x y
  rw [← integral_add ix iy] at le
  apply le_trans _ (le.trans_eq (by unfold w; ring))
  exact integral_mono (cm.comp (line t)).norm.integrableOn_Icc (ix.add iy)
    (fun x => Complex.norm_le_abs_re_add_abs_im (capField tile δ (d.physical (x, t))))

end SquarePacking.WastedSpace.SharpWaste.Charging
