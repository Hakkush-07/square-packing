module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafTravel
public import SquarePacking.WastedSpace.SharpWaste.Gap.NearLabels
public import SquarePacking.WastedSpace.SharpWaste.Spans.SafeMarginal
import Mathlib.Tactic.Linarith

/-! # Transport of local exceptional sets to physical boxes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {ι : Type} {tile : ι → UnitSquare} {δ T y h H B z u : ℝ}
    {d : TransportDirection} {D : ℝ → ℝ}

private theorem local_image (budget : EntryBudget tile δ d G T D)
    (hv : ContDiff ℝ 1 w) {t : ℝ} (ht : t ∈ Icc r T)
    {U I : Set ℝ} (mu : MeasurableSet U) (mi : MeasurableSet I) :
    volume (G.position t '' (U ∩ I)) ≤ volume (U ∩ I) + ENNReal.ofReal (∫ x in I, D x) := by
  classical
  let J := fun x => if x ∈ I then G.jacobian t x else (1 : ℝ)
  have der (x) (hx : x ∈ U ∩ I) : HasDerivWithinAt (G.position t) (J x) (U ∩ I) x := by
    rw [show J x = G.jacobian t x from ite_eq_left hx.2]
    exact (G.hasDerivAt_position hv t x).hasDerivWithinAt
  refine (section_image_le_measure_add_jacobian_error (mu.inter mi) der).trans
    (add_le_add le_rfl ?_)
  rw [ofReal_integral_eq_lintegral_ofReal budget.integrable.integrableOn
    (ae_of_all _ budget.nonneg),← lintegral_indicator mi]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ I
  · simp only [J,ite_eq_left hx,indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (budget.jac x t ht)
  simp [J,hx]

/-- The same entering-label test works for every section of the box.
Only the Jacobian error of that neighborhood enters the estimate. -/
theorem physical_labels (budget : EntryBudget tile δ d G T D)
    (hv : ContDiff ℝ 1 w) {t : ℝ} (ht : t ∈ Icc r T)
    (ph : 0 < h) (small : B ≤ h) {c : ℝ}
    (localCost : neighborhoodCost D (2 * h) c ≤ B)
    {U : Set ℝ} (mu : MeasurableSet U) {e : ℝ}
    (test : volume (U ∩ Icc (c - 2 * h) (c + 2 * h)) ≤ ENNReal.ofReal e) :
    let z := G.position t c
    volume (G.position t '' U ∩ Icc (z - h) (z + h)) ≤ ENNReal.ofReal e + ENNReal.ofReal B := by
  intro z
  let I := Icc (c - 2 * h) (c + 2 * h)
  have cov := budget.covers hv (x := c) (a := z) (R := h) ht
    (by positivity : 0 < 2 * h) (by
      change (∫ x in I, D x) ≤ B at localCost
      rw [show G.position t c = z from rfl,sub_self,abs_zero]
      unfold I at localCost
      linarith)
  have sub : G.position t '' U ∩ Icc (z - h) (z + h) ⊆ G.position t '' (U ∩ I) := by
    rintro _ ⟨⟨x,hx,rfl⟩,inBox⟩
    obtain ⟨l,hl,eq⟩ := cov inBox
    exact ⟨x,⟨hx,(G.bijective t).injective eq ▸ hl⟩,rfl⟩
  exact (measure_mono sub).trans ((local_image budget hv ht mu measurableSet_Icc).trans
    (add_le_add test (ENNReal.ofReal_le_ofReal localCost)))

end SquarePacking.WastedSpace.SharpWaste.Gap
