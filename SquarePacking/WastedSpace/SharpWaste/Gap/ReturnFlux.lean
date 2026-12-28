module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CrossFlux
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnPaths
import Mathlib.Tactic.Linarith

/-! # Taking an error bound on stable labels to a curved end -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {v u : Point → ℝ} {s t₀ a b l r : ℝ}

/-- In physical abscissas the crossing Jacobian is at least the reciprocal
of the vertical Jacobian. Pay at most twice the distortion on stable
labels and six times the distortion if stability fails anywhere. -/
theorem return_flux (F : TransverseFlow v s) (G : TransverseFlow u t₀)
    (hv : ContDiff ℝ 1 v) (perp : ∀ p, v p.swap = -u p) (anchor : s ∈ Icc l r)
    {c : ℝ} {E : Set ℝ} (me : MeasurableSet E)
    (time : ∀ x ∈ E, G.position x c ∈ Icc l r)
    (labels : ∀ x ∈ E, crossingLabel G F c x ∈ Icc a b)
    {R : ℝ → ℝ} (nn : ∀ x, 0 ≤ R x) (cap : ∀ x, R x ≤ 2)
    {D : ℝ → ℝ≥0∞} (md : Measurable D)
    (low : ∀ x ∈ E, crossingLabel G F c x ∈ stableLabels F a b l r →
      ENNReal.ofReal (R x) ≤ D (crossingLabel G F c x)) :
    (∫⁻ x in E, ENNReal.ofReal (R x)) ≤
      (∫⁻ y in Icc a b, D y) + ENNReal.ofReal (6 * windowCost F a b l r v) := by
  let X := crossingLabel G F c
  let k := crossingRate G F c
  obtain ⟨J,ij,nj,mass,bound⟩ := window_distortion F hv a b anchor
  rw [← mass,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (ij.const_mul 6)
    (ae_of_all _ fun y => mul_nonneg (by norm_num) (nj _)),← lintegral_add_left md]
  have sub : X '' E ⊆ Icc a b := image_subset_iff.mpr fun _ hx => labels _ hx
  apply le_trans _ (lintegral_mono_set sub)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := k) me
    (fun x _ => (crossing_derivative G F hv perp c x).hasDerivWithinAt)
    (crossing_increasing G F hv perp c).injective.injOn]
  apply setLIntegral_mono' me
  intro x hx
  let z := X x
  let j := F.jacobian (G.position x c) z
  have pj : 0 < j := F.jacobian_pos ..
  have pk : 0 < k x := crossing_positive ..
  have top : j ≤ 1 + J z := by linarith [(abs_le.mp (bound _ (time x hx) z)).2]
  have jac : 1 ≤ k x * j := by
    unfold k crossingRate j z X
    rw [div_mul_cancel₀ _ (F.jacobian_pos ..).ne']
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_of_pos pk]
  refine le_trans (b := ENNReal.ofReal (k x) * ENNReal.ofReal (j * R x)) ?_
    (mul_le_mul_right ?_ _)
  · rw [← ENNReal.ofReal_mul pk.le,← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (nn x) jac)
  have rough := (mul_le_mul_of_nonneg_right top (nn x)).trans_eq (add_mul _ _ _)
  have extra := mul_le_mul_of_nonneg_left (cap x) (nj z)
  by_cases good : ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t z
  · apply le_trans _ (add_le_add (low x hx ⟨labels x hx,good⟩) le_rfl)
    rw [← ENNReal.ofReal_add (nn x) (mul_nonneg (by norm_num) (nj z))]
    exact ENNReal.ofReal_le_ofReal (by linarith [nj z])
  push Not at good
  obtain ⟨t,ht,small⟩ := good
  apply le_trans _ le_add_self
  exact ENNReal.ofReal_le_ofReal (by
    linarith [cap x,(abs_le.mp (bound t ht z)).1])

end SquarePacking.WastedSpace.SharpWaste.Gap
