module

public import SquarePacking.WastedSpace.SharpWaste.WindowMaximum
public import SquarePacking.WastedSpace.SharpWaste.WindowResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scalar component on a packing window

The budget controls the radius-ten waste at every point in the
window. Combine this observation with the bound on a unit interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {v : Point → ℝ} {t₀ : ℝ}

theorem swept_nonneg (F : TransverseFlow v t₀) {w : Point → ℝ} (nw : ∀ z, 0 ≤ w z)
    (a b : ℝ) {l r : ℝ} (lr : l ≤ r) : 0 ≤ Restart.swept F w a b l r := by
  rw [Restart.swept, intervalIntegral.integral_of_le lr]
  exact integral_nonneg fun _ => integral_nonneg fun _ => nw _

theorem waste_in_window (F : TransverseFlow v t₀) (speed : ∀ p, ‖v p‖ ≤ 1)
    {tile : ι → UnitSquare} (hd : Pairwise fun i j =>
      Disjoint (tile i).openTile (tile j).openTile) (d : TransportDirection)
    {a b l r : ℝ} (ab : a ≤ b) (time : l + 2 ≤ r)
    (wide : ∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b)
    {z : Point} (hz : z ∈ sweptRegion F a b l r) :
    wasteAt tile (d.physical z) ≤ Restart.swept F (windowDensity tile ∘ d.physical) a b l r := by
  let : Countable ι := countable_tiles tile hd
  have mh : MeasurableSet (sectionHoles tile d) :=
    (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl.preimage
      d.physical.continuous.measurable
  obtain ⟨U, _, cost, cover⟩ := buffered_holes F speed ab time wide mh
  rw [section_density] at cost
  have nw (p) : 0 ≤ (windowDensity tile ∘ d.physical) p := ENNReal.toReal_nonneg
  rw [wasteAt, ← d.localWaste_preimage_physical, ← ENNReal.ofReal_le_ofReal_iff
    (swept_nonneg F nw a b (by linarith : l ≤ r)), ENNReal.ofReal_toReal
    (localWaste_ne_top _ _ _)]
  exact (measure_mono ((inter_subset_inter (disk_mono _ (by norm_num : (10 : ℝ) ≤ 60))
    Subset.rfl).trans (cover z hz))).trans cost

theorem component_maximum (F : TransverseFlow v t₀)
    (hv : ContDiff ℝ 1 v) (speed : ∀ p, ‖v p‖ ≤ 1) (d : TransportDirection)
    {a b l r A C : ℝ} (anchor : t₀ ∈ Icc l r)
    (wide : ∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b)
    {f w : Point → ℝ} (cf : ContDiff ℝ 1 f) (cw : Continuous w)
    (cap : ∀ p, |f p| ≤ 1)
    (grad : ∀ p, ‖fderiv ℝ f (d.physical p)‖ ≤ A * w p)
    (vel : ∀ p, |transverseDerivative v p| ≤ C * w p)
    (localGrad : ∀ p ∈ sweptRegion F a b l r, ‖fderiv ℝ f (d.physical p)‖ ≤
      A * Restart.swept F w a b l r)
    {z : Point} (hz : z ∈ sweptRegion F a b l r) :
    |f (d.physical z)| ≤ (∫ x in Icc a b, |f (d.physical (x, t₀))|) +
      (3 * A + C) * Restart.swept F w a b l r := by
  let g := f ∘ d.physical
  have cg : ContDiff ℝ 1 g := cf.comp d.physical.toContinuousLinearEquiv.contDiff
  have size (p) : ‖fderiv ℝ g p‖ ≤ ‖fderiv ℝ f (d.physical p)‖ := by
    have eq := (cf.differentiable_one (d.physical p)).hasFDerivAt.comp p
      d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have h := (fderiv ℝ f (d.physical p)).le_opNorm (d.physical y)
    rw [d.physical.norm_map] at h
    unfold g
    rw [eq.fderiv]
    exact h
  have bound (p) (hp : p ∈ sweptRegion F a b l r) :
      |transverseDerivative g p| ≤ A * Restart.swept F w a b l r := by
    have step := (fderiv ℝ g p).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at step
    exact step.trans ((size p).trans (localGrad p hp))
  let u := fun p => (A + C) * w p
  have rate (p) : ‖fderiv ℝ g p‖ + |transverseDerivative v p| ≤ u p := by
    unfold u
    rw [add_mul]
    exact add_le_add ((size p).trans (grad p)) (vel p)
  have nu (p) : 0 ≤ u p := (add_nonneg (norm_nonneg _) (abs_nonneg _)).trans (rate p)
  have h := material_integral F hv speed cg (w := u) (continuous_const.mul cw) nu
    (fun p => cap (d.physical p)) rate anchor hz.1 a b
  unfold u at h
  rw [swept_multiple] at h
  have w₁ : F.position z.2 a + 1 ≤ F.position z.2 b := by linarith [wide z.2 hz.1]
  have top := unit_maximum cg w₁ (fun x hx => bound (x, z.2) ⟨hz.1, hx⟩) hz.2
  change |g (z.1, z.2)| ≤ (∫ x in Icc a b, |g (x, t₀)|) + _
  linarith only [top, h]

end SquarePacking.WastedSpace.SharpWaste
