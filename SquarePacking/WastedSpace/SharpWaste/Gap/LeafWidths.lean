module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafMass
import Mathlib.Tactic.Linarith

/-! # Physical widths of sets of material labels on an observed leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def sectionWidth (F : TransverseFlow v s) (G : TransverseFlow w r) (c : ℝ) (U : Set ℝ) :=
  volume (crossingLabel G F c ⁻¹' U)

/-- Physical width has density 1/(1 + slope²) relative to flux. The
error is proportional to the tested width, even for fragmented sets. -/
theorem TransversePair.width_bounds (h : TransversePair F G)
    (c : ℝ) {U : Set ℝ} (mu : MeasurableSet U) {A : ℝ} (slow : ∀ z, |w z| ≤ A) :
    sectionWidth F G c U ≤ (∫⁻ l in U, leafJac F G c l) ∧
    (∫⁻ l in U, leafJac F G c l) ≤ ENNReal.ofReal (1 + A ^ 2) * sectionWidth F G c U := by
  have ms := (crossing_increasing G F h.smooth h.normal c).monotone.measurable mu
  have eq : leafX F G c ⁻¹' (crossingLabel G F c ⁻¹' U) = U := by
    ext l
    rw [mem_preimage,mem_preimage,h.leaf_label]
  have bound := h.mass_bounds c ms slow
  unfold leafMass at bound
  rwa [eq] at bound

end SquarePacking.WastedSpace.SharpWaste.Gap
