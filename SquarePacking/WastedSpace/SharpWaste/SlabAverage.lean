module

public import SquarePacking.WastedSpace.SharpWaste.SlabFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact multiplicity of a family of material slabs

At every height the section integral is computed with the
Jacobian of its own rebased flow. The two neighborhood integrals
then give exactly the product of the side lengths.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ}

theorem slab_nonneg (F : TransverseFlow v s)
    {w : Point → ℝ} (nw : ∀ p, 0 ≤ w p) (R : ℝ) {H : ℝ} (ph : 0 < H)
    (p : Point) : 0 ≤ slabMass F w R H p :=
  swept_nonneg _ nw _ _ (by linarith)

theorem slab_average (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) (iw : Integrable w)
    {R H : ℝ} (pr : 0 < R) (ph : 0 < H) :
    Integrable (slabMass F w R H) ∧
    (∫ p, slabMass F w R H p) = 2 * R * (2 * H * ∫ z, w z) := by
  let f := fun t => ∫ x, w (x, t)
  have mf : Measurable f := cw.stronglyMeasurable.integral_prod_left'.measurable
  have ip : Integrable w ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact iw
  have ii : Integrable f := ip.integral_prod_right
  obtain ⟨_, im, e⟩ := neighborhood_cost mf ii ph
  have row (t) : (∫ x, slabMass F w R H (x, t)) = 2 * R * neighborhoodCost f H t := by
    rw [(slabMass_row F hv cw nw iw pr ph t).2]
    have eq : (volume : Measure Point).restrict {p | p.2 ∈ Icc (t - H) (t + H)} =
        volume.prod (volume.restrict (Icc (t - H) (t + H))) := by
      have h : {p : Point | p.2 ∈ Icc (t - H) (t + H)} =
          univ ×ˢ Icc (t - H) (t + H) := by ext; simp
      rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have i := iw.integrableOn (s := {p : Point | p.2 ∈ Icc (t - H) (t + H)})
    rw [IntegrableOn, eq] at i
    rw [eq, integral_prod_symm w i]
    rfl
  have cm := continuous_slabMass F hv cw pr H
  rw [Measure.volume_eq_prod]
  have i : Integrable (slabMass F w R H) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' cm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (slabMass_row F hv cw nw iw pr ph t).1, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (slab_nonneg F nw R ph _), row]
    exact im.const_mul _
  refine ⟨i, ?_⟩
  rw [integral_prod_symm _ i, integral_prod_symm _ ip]
  simp only [row, integral_const_mul, e]
  rfl

end SquarePacking.WastedSpace.SharpWaste
