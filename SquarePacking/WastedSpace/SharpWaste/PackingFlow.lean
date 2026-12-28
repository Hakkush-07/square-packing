module

public import SquarePacking.WastedSpace.SharpWaste.ComponentGradient
public import SquarePacking.WastedSpace.SharpWaste.WindowDensity
public import SquarePacking.Transport.FlowDerivativeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Capped fields and their material flows

The derivative bounds hold everywhere, including uncovered points.
Both coordinate conventions use the same cap and the same waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open scoped NNReal

theorem field_gradients :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ p,
        ‖fderiv ℝ (signedField tile δ) p‖ ≤ C * wasteAt tile p ∧
        ‖fderiv ℝ (smoothComponent tile (crossCap δ)) p‖ ≤ C * wasteAt tile p ∧
        ‖fderiv ℝ (capVelocity tile δ) p‖ ≤ C * wasteAt tile p := by
  obtain ⟨C, hc, grad⟩ := component_gradient (by norm_num : (0 : ℝ) < 40)
  refine ⟨C, hc, ?_⟩
  intro ι tile hd δ hp hs p
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans
      ((norm_capVector hp hs q).trans_le (min_le_right ..))
  have small : δ ≤ 40 := by linarith [Real.pi_le_four]
  have le (q r : UnitSquare) : 9 * orientationDist q.angle r.angle ≤
      40 * orientationDist q.angle r.angle :=
    mul_le_mul_of_nonneg_right (by norm_num) ((abs_nonneg _).trans (abs_inclination_sub_le q r))
  exact ⟨grad tile hd (signedCap δ) (fun q => (abs_signedCap_le hp.le q).trans small)
      (fun q r => (cap_components_le hp hs q r).1.trans (le q r)) p,
    grad tile hd (crossCap δ) (fun q => (cross q).trans small)
      (fun q r => (cap_components_le hp hs q r).2.trans (le q r)) p,
    grad tile hd (slopeWeight δ) (fun q => (abs_slopeWeight_le hp q).trans
      (by linarith [Real.pi_le_four])) (slopeWeight_lipschitz hp hs) p⟩

theorem section_derivative (d : TransportDirection) {f : Point → ℝ}
    (hf : ContDiff ℝ 1 f) (p : Point) :
    |transverseDerivative (d.sectionVelocity f) p| ≤ ‖fderiv ℝ f (d.physical p)‖ := by
  have size : ‖d.physical (1, 0)‖ = 1 := by
    rw [d.physical.norm_map]
    simp
  have step := (fderiv ℝ f (d.physical p)).le_opNorm (d.physical (1, 0))
  rw [size, mul_one, Real.norm_eq_abs] at step
  cases d with
  | vertical =>
    change |fderiv ℝ (-f) p (1, 0)| ≤ _
    rw [fderiv_neg, neg_apply, abs_neg]
    exact step
  | horizontal =>
    let d := TransportDirection.horizontal
    have h := ((hf.differentiable_one (d.physical p)).hasFDerivAt.comp p
      d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    change |fderiv ℝ (f ∘ d.physical) p (1, 0)| ≤ _
    rw [h.fderiv]
    exact step

theorem packing_flow :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ContDiff ℝ 1 v ∧ (∀ p, |transverseDerivative v p| ≤ C * wasteAt tile (d.physical p)) ∧
      ∀ s, Nonempty (TransverseFlow v s) := by
  obtain ⟨C, hc, grad⟩ := field_gradients
  refine ⟨C, hc, ?_⟩
  intro ι tile hd δ hp hs d v
  obtain ⟨_, reg, size⟩ := field_regular hd hp hs
  let f := capVelocity tile δ
  have cf : ContDiff ℝ 1 f := reg.of_le (by simp)
  have cv : ContDiff ℝ 1 v := by
    cases d with
    | vertical => exact cf.neg
    | horizontal => exact cf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  refine ⟨cv, fun p => (section_derivative d cf p).trans
    (grad tile hd hp hs (d.physical p)).2.2, ?_⟩
  let L : ℝ≥0 := ⟨C * (diskArea 10).toReal, by positivity⟩
  have lip : LipschitzWith L f := lipschitzWith_of_nnNorm_fderiv_le cf.differentiable_one
    (fun p => (grad tile hd hp hs p).2.2.trans (mul_le_mul_of_nonneg_left
      (wasteAt_le tile p) hc.le))
  have vel : ∀ p, ‖v p‖ ≤ (⟨2 * δ, by positivity⟩ : ℝ≥0) := by
    intro p
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using
      (size _).2
  intro s
  apply TransverseFlow.exists_of_bounded_lipschitz cv.continuous vel (K := L) _ s
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  cases d with
  | vertical => simpa [v, TransportDirection.sectionVelocity] using lip.dist_le_mul (x, t) (y, t)
  | horizontal => simpa [v, TransportDirection.sectionVelocity] using lip.dist_le_mul (t, x) (t, y)

end SquarePacking.WastedSpace.SharpWaste
