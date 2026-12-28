module

public import SquarePacking.WastedSpace.SharpWaste.PackingFlow
public import SquarePacking.Transport.PhaseControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth phase source for the tapered velocity

Use the secant of the smoothed signed component. On a tile below
half the cap, its absolute value differs from the inclination by at
most the smoothing error. The derivative has an extra tilt factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {δ : ℝ}

def windowSource (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (z : Point) :=
  (Real.cos (signedField tile δ (d.physical z)))⁻¹ - 1

theorem signed_bound (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (z : Point) : |signedField tile δ z| ≤ δ :=
  (smoothComponent_regular hd hp.le (abs_signedCap_le hp.le)).2 z

private theorem half_cos {s : ℝ} (hs : |s| ≤ slopeCutoffAngle) : 1 / 2 ≤ Real.cos s := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs s]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  unfold slopeCutoffAngle at hs
  linarith [Real.pi_pos]

theorem window_source_regular (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (d : TransportDirection) :
    ContDiff ℝ 1 (windowSource tile δ d) ∧
    ∀ z, |1 + windowSource tile δ d z| ≤ 2 := by
  let g := signedField tile δ ∘ d.physical
  have cg : ContDiff ℝ 1 g :=
    ((contDiff_signedField tile hd hp).of_le (by simp)).comp
      d.physical.toContinuousLinearEquiv.contDiff
  have h (p) : 1 / 2 ≤ Real.cos (g p) := half_cos ((signed_bound hd hp _).trans hs)
  refine ⟨(cg.cos.inv (fun p => by linarith [h p])).sub contDiff_const, ?_⟩
  intro p
  change |1 + ((Real.cos (g p))⁻¹ - 1)| ≤ _
  rw [add_sub_cancel, abs_of_pos (inv_pos.mpr (by linarith [h p])),
    inv_eq_one_div, div_le_iff₀ (by linarith [h p])]
  linarith [h p]

theorem source_gradient :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection, ∀ z,
      |transverseDerivative (windowSource tile δ d) z| ≤
        C * |signedField tile δ (d.physical z)| * wasteAt tile (d.physical z) := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  refine ⟨4 * A, by positivity, ?_⟩
  intro ι tile hd δ hp hs d z
  let g := signedField tile δ
  let s := g (d.physical z)
  let r := fun x => (Real.cos x)⁻¹ - 1
  have hcos := half_cos ((signed_bound hd hp (d.physical z)).trans hs)
  change 1 / 2 ≤ Real.cos s at hcos
  have ne : Real.cos s ≠ 0 := by linarith
  have dr : HasDerivAt r (Real.sin s / Real.cos s ^ 2) s := by
    simpa only [r, Pi.inv_apply, sub_zero, neg_neg] using
      (((Real.hasDerivAt_cos s).inv ne).sub_const 1)
  have dc := ((contDiff_signedField tile hd hp).differentiable (by simp)
    (d.physical z)).hasFDerivAt.comp z
      d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  change HasDerivAt r _ ((signedField tile δ ∘ d.physical) z) at dr
  have dr' := dr.comp_hasFDerivAt z dc
  have eq : fderiv ℝ (windowSource tile δ d) z = (Real.sin s / Real.cos s ^ 2) •
      (fderiv ℝ g (d.physical z)).comp
        d.physical.toContinuousLinearEquiv.toContinuousLinearMap :=
    dr'.fderiv
  have h : |Real.sin s / Real.cos s ^ 2| ≤ 4 * |s| := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (Real.cos s)), div_le_iff₀ (sq_pos_of_ne_zero ne)]
    apply Real.abs_sin_le_abs.trans
    have sq : 1 / 4 ≤ Real.cos s ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left sq (abs_nonneg s)]
  have hw : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have a := (fderiv ℝ g (d.physical z)).le_opNorm (d.physical (1, 0))
  rw [d.physical.norm_map, show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at a
  unfold transverseDerivative
  rw [eq, smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul h (a.trans (grad tile hd hp hw _).1) (abs_nonneg _)
    (by positivity)).trans_eq (by unfold s g; ring)

theorem section_tangent_error (d : TransportDirection) (f : Point → ℝ)
    (q : UnitSquare) (z : Point) :
    |-d.sectionVelocity f z - Real.tan (d.sectionTile q).angle| =
      |f (d.physical z) - Real.tan q.signedAngle| := by
  cases d with
  | vertical => simp [TransportDirection.sectionVelocity, TransportDirection.sectionTile,
      TransportDirection.physical, UnitSquare.canonical]
  | horizontal =>
    change |-f z.swap - Real.tan (-q.signedAngle)| = |f z.swap - Real.tan q.signedAngle|
    rw [Real.tan_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]

end SquarePacking.WastedSpace.SharpWaste
