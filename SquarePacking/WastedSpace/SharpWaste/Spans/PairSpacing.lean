module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PhaseLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spacing of the transported pair

The label bound is imposed at the point where the span starts.
Controlling the integral over a label neighborhood gives spacing
at every other time, including on the backwards span.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ s r y h H B : ℝ}
    {d : TransportDirection} {v : Point → ℝ} {D : ℝ → ℝ} {F : TransverseFlow v s}

def Safe (F : TransverseFlow v s) (D : ℝ → ℝ) (y h H B z : ℝ) :=
  D (F.label (z,y)) ≤ H ∧ neighborhoodCost D (2 * h) (F.label (z,y)) ≤ B

theorem entry_spacing (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r) (ph : 0 < h) (small : B ≤ h)
    {z u : ℝ} (good : Safe F D y h H B z) (near : |u - z| ≤ h) :
    ∀ t ∈ Icc s r, |move F y t u - move F y t z - (u - z)| ≤ 2 * B := by
  let a := F.label (z,y)
  let b := F.label (u,y)
  have ea : F.position y a = z := F.position_label (z,y)
  have eb : F.position y b = u := F.position_label (u,y)
  have local' : (∫ t in Icc (a - 2 * h) (a + 2 * h), D t) ≤ B := good.2
  have incl := budget.covers hv (x := a) (a := z) (R := h) hy
    (by positivity : 0 < 2 * h) (by rw [ea,sub_self,abs_zero]; linarith)
  obtain ⟨c,hc,eq⟩ := incl (show u ∈ Icc (z - h) (z + h) from
    ⟨by linarith [(abs_le.mp near).1],by linarith [(abs_le.mp near).2]⟩)
  have hb : b ∈ Icc (a - 2 * h) (a + 2 * h) := (F.bijective y).injective
    (eq.trans eb.symm) ▸ hc
  have bound (t) (ht : t ∈ Icc s r) :
      |F.position t b - F.position t a - (b - a)| ≤ B := by
    rcases le_total a b with ab|ba
    · exact (budget.width hv ab ht).trans ((setIntegral_mono_set budget.integrable.integrableOn
        (ae_of_all _ budget.nonneg) (Filter.Eventually.of_forall
          (Icc_subset_Icc (by linarith) hb.2))).trans local')
    rw [← abs_neg,neg_sub,show b - a - (F.position t b - F.position t a) =
      F.position t a - F.position t b - (a - b) by ring]
    exact (budget.width hv ba ht).trans ((setIntegral_mono_set budget.integrable.integrableOn
      (ae_of_all _ budget.nonneg) (Filter.Eventually.of_forall
        (Icc_subset_Icc hb.1 (by linarith)))).trans local')
  intro t ht
  have now := bound y hy
  rw [ea,eb] at now
  change |F.position t b - F.position t a - (u - z)| ≤ _
  rw [abs_le] at now ⊢
  constructor <;> linarith [(abs_le.mp (bound t ht)).1,(abs_le.mp (bound t ht)).2]

end SquarePacking.WastedSpace.SharpWaste.Spans
