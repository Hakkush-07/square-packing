module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalResidual
public import SquarePacking.WastedSpace.SharpWaste.SelectedSlope

/-! # Changing the reference section preserves the endpoints and the accumulated turns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

variable {v w q : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem rebase_crossing (F : TransverseFlow v s) (G : TransverseFlow w r) (u c x : ℝ) :
    crossingLabel G (rebase F u) c x = F.position u (crossingLabel G F c x) := by
  apply ((rebase F u).bijective (G.position x c)).injective
  rw [rebase_position]
  exact ((rebase F u).position_label (x,G.position x c)).trans
    (F.position_label (x,G.position x c)).symm

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem rebased (u : ℝ) : TransversePair (rebase F u) G :=
  ⟨h.smooth,h.other,h.normal,h.slow⟩

theorem rebase_leaf (u c z : ℝ) :
    leafX (rebase F u) G c (F.position u z) = leafX F G c z := by
  apply (h.rebased u).labels c |>.injective
  rw [(h.rebased u).leaf_label,rebase_crossing,h.leaf_label]

theorem rebase_carry (u a b : ℝ) : carryX (rebase F u) G a b = carryX F G a b := by
  funext x
  simp only [carryX,Function.comp_apply,rebase_crossing,h.rebase_leaf]

theorem rebase_turns (u a b : ℝ) (q : Point → ℝ) :
    physicalTurns (rebase F u) G q a b = physicalTurns F G q a b := by
  funext x
  simp only [physicalTurns,Function.comp_apply,leafTurns,leafTime,rebase_crossing,h.rebase_leaf,
    flightTurns,TransverseFlow.sectionPath,rebase_position]

end TransversePair

theorem PhysicalResidual.rebase_iff {n : ℕ} {L δ σ γ a b : ℝ}
    {P : Packing (Fin n) L L} {F : TransverseFlow (returnVelocity P δ) s}
    (h : TransversePair F G) (u : ℝ) (X : Set ℝ) (E : ℝ → ℝ≥0∞) :
    PhysicalResidual (rebase F u) G σ γ a b X E ↔ PhysicalResidual F G σ γ a b X E := by
  simp only [PhysicalResidual,h.rebase_carry,h.rebase_turns]

end SquarePacking.WastedSpace.SharpWaste.Gap
