module

public import SquarePacking.WastedSpace.SharpWaste.Box
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two local Poincaré inequalities from coordinate lines

The integral of each partial derivative pays for one leg of an axis-parallel
path. The two orders of travel give a square-integral bound with no factor
depending on the side length.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {f : Point → ℝ} {r : ℝ}

/-- Absolute variation in a fixed direction per unit area. -/
def directionalCost (f : Point → ℝ) (v p : Point) : ℝ := |fderiv ℝ f p v|

theorem continuous_directionalCost (hf : ContDiff ℝ 1 f) (v : Point) :
    Continuous (directionalCost f v) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))).abs

/-- Cost of both coordinate derivatives on a square. -/
def boxVariation (z : Point) (r : ℝ) (f : Point → ℝ) : ℝ :=
  (∫ p in box z r, directionalCost f (1, 0) p) + ∫ p in box z r, directionalCost f (0, 1) p

theorem boxVariation_nonneg (z : Point) (r : ℝ) (f : Point → ℝ) :
    0 ≤ boxVariation z r f :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

/-- Pay for the difference along a line by the variation on any enclosing segment. -/
theorem segment_bound {v : Point} {s : ℝ → Point} (hf : ContDiff ℝ 1 f)
    (hs : Continuous s) (deriv : ∀ x, HasDerivAt s v x)
    {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f (s x) - f (s y)| ≤ ∫ u in Icc a b, directionalCost f v (s u) := by
  let g (u) := fderiv ℝ f (s u) v
  have cg : Continuous g := ((hf.continuous_fderiv one_ne_zero).comp hs).clm_apply
    continuous_const
  have d (u) : HasDerivAt (f ∘ s) (g u) u :=
    (hf.differentiable_one (s u)).hasFDerivAt.comp_hasDerivAt u (deriv u)
  change |(f ∘ s) x - (f ∘ s) y| ≤ _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (cg.intervalIntegrable y x), ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_mono_set cg.abs.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx))))

/-- For a square of side `2r`, the first absolute moment costs `2r V` and the
second moment costs `V²`, where `V` is the sum of the two integrated absolute
partial derivatives. The field need not vanish near the boundary. -/
theorem box_poincare (z : Point) (hr : 0 < r) (hf : ContDiff ℝ 1 f) :
    (∫ p in box z r, |f p - boxMean z r f|) ≤ 2 * r * boxVariation z r f ∧
    (∫ p in box z r, (f p - boxMean z r f) ^ 2) ≤ boxVariation z r f ^ 2 := by
  let I := Icc (z.1 - r) (z.1 + r)
  let J := Icc (z.2 - r) (z.2 + r)
  let h := directionalCost f (1, 0)
  let v := directionalCost f (0, 1)
  let A (y : ℝ) := ∫ x in I, h (x, y)
  let B (x : ℝ) := ∫ y in J, v (x, y)
  have prod : (volume : Measure Point).restrict (box z r) =
      (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  have ih := integrableOn_box (continuous_directionalCost hf (1, 0)) z r
  have iv := integrableOn_box (continuous_directionalCost hf (0, 1)) z r
  rw [IntegrableOn, prod] at ih iv
  have mass : boxVariation z r f = (∫ y in J, A y) + ∫ x in I, B x := by
    rw [boxVariation, prod, integral_prod_symm h ih, integral_prod v iv]
  rw [mass]
  apply oscillation_of_slices hr hf.continuous ih.integral_prod_right iv.integral_prod_left
  intro p hp q hq
  apply (abs_sub_le _ (f (q.1, p.2)) _).trans
  exact add_le_add (segment_bound (v := (1, 0)) (s := fun x => (x, p.2)) hf
    (continuous_id'.prodMk continuous_const)
    (fun x => (hasDerivAt_id' x).prodMk (hasDerivAt_const x _)) hp.1 hq.1)
    (segment_bound (v := (0, 1)) (s := fun y => (q.1, y)) hf
      (continuous_const.prodMk continuous_id')
      (fun y => (hasDerivAt_const y _).prodMk (hasDerivAt_id' y)) hp.2 hq.2)

/-- For a pointwise operator norm estimate the same majorant controls both directions. -/
theorem boxVariation_le {z : Point} (hf : ContDiff ℝ 1 f) {w : Point → ℝ}
    (hw : IntegrableOn w (box z r)) (bound : ∀ p ∈ box z r, ‖fderiv ℝ f p‖ ≤ w p) :
    boxVariation z r f ≤ 2 * ∫ p in box z r, w p := by
  have axis (v : Point) (hv : ‖v‖ = 1) :
      (∫ p in box z r, directionalCost f v p) ≤ ∫ p in box z r, w p := by
    apply setIntegral_mono_on (integrableOn_box (continuous_directionalCost hf v) z r)
      hw (measurableSet_box z r)
    intro p hp
    have h := (fderiv ℝ f p).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at h
    exact h.trans (bound p hp)
  rw [two_mul]
  exact add_le_add (axis _ (by simp)) (axis _ (by simp))

end SquarePacking.WastedSpace.SharpWaste
