module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafCoordinates
import Mathlib.Tactic.Linarith

/-! # Exact section mass and the quadratic correction for tilt -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def leafMass (F : TransverseFlow v s) (G : TransverseFlow w r) (c : ℝ) (U : Set ℝ) :=
  ∫⁻ y in leafX F G c ⁻¹' U, leafJac F G c y

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem mass_eq (c : ℝ) {U : Set ℝ} (mu : MeasurableSet U) :
    leafMass F G c U = ∫⁻ x in U, ENNReal.ofReal (1 + w (G.position x c,x) ^ 2) := by
  have eq : leafX F G c ⁻¹' U = crossingLabel G F c '' U := by
    ext y
    constructor
    · intro hy
      exact ⟨_,hy,h.leaf_label c y⟩
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,h.leaf_inverse]
  rw [leafMass,eq,lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F c) mu
    (fun x _ => (crossing_derivative G F h.smooth h.normal c x).hasDerivWithinAt)
    (h.labels c).1.injOn]
  apply lintegral_congr
  intro x
  rw [abs_of_pos (crossing_positive ..),leafJac,leafTime,h.leaf_inverse,
    ← ENNReal.ofReal_mul (crossing_positive ..).le,crossingRate,
    div_mul_cancel₀ _ (F.jacobian_pos ..).ne']

theorem mass_bounds (c : ℝ) {U : Set ℝ} (mu : MeasurableSet U) {A : ℝ} (slow : ∀ z, |w z| ≤ A) :
    volume U ≤ leafMass F G c U ∧
    leafMass F G c U ≤ ENNReal.ofReal (1 + A ^ 2) * volume U := by
  rw [h.mass_eq c mu]
  constructor
  · rw [← one_mul (volume U),← setLIntegral_const]
    apply setLIntegral_mono' mu
    intro x _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  rw [← setLIntegral_const]
  apply setLIntegral_mono' mu
  intro x _
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (sq_le_sq.mpr
    ((slow _).trans (le_abs_self _))))

theorem mass_upper (c : ℝ) {U : Set ℝ} (mu : MeasurableSet U) :
    leafMass F G c U ≤ 2 * volume U := by
  apply (h.mass_bounds c mu h.symm.slow).2.trans
  apply mul_le_mul_left
  norm_num [ENNReal.ofReal_le_iff_le_toReal]

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
