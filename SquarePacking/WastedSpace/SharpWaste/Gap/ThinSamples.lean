module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingScale
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeasuredHistory
import Mathlib.Tactic.Linarith

/-! # Thinness of missing strips before choosing the displacement -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}

variable {a E η e y θ H : ℝ} {positive : Bool} {g stride d : ℕ}

/-- The choice of the displacement can depend on the remaining
observation tests. The bound holds for every mesh with these allowances. -/
def ThinSamples (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (y H θ a η e : ℝ) (positive : Bool) (g stride d : ℕ) :=
  let w := x ^ 12 / ((stride * d : ℕ) * a)
  ∀ {R : Index f → Work} {side : Bool} {p q l u B τ t short S η' E rate b : ℝ} {m : ℕ}
    {ok : ℝ → Prop} (mesh : BandMesh f R false side p q y l u B (η * x ^ 24) τ t short S η' E
      g stride m (clockShift .horizontal side positive w) e rate b (η * x ^ 24) ok),
    Thin mesh.gaps mesh.gapStart mesh.gapEnd x H θ

theorem thin_samples {cost : ℝ → ℝ}
    (pair : TransversePair (f true).flow (f false).flow)
    (budget : EntryBudget P.pinwheelCompletion δ .horizontal (f false).flow r cost)
    (hy : y ∈ Icc s r) (px : 0 < x) (pa : 0 < a) (pg : 0 < g)
    (pk : 0 < stride) (pd : 0 < d) (ph : 0 ≤ H)
    (fine : ThinGrid H θ a η g d) (acc : stride * e ≤ η)
    (large : g / (d * a) * stripFactor H a g d ≤ θ / 6 * x ^ 12 ∧ E ≤ θ / 6 * x ^ 6)
    (entry : (∫ z, cost z) ≤ E * x ^ 18) :
    ThinSamples f y H θ a η e positive g stride d := by
  intro R side p q l u B τ t short S η' E' rate b m ok mesh
  exact mesh.gap_thin budget pair hy ph (thin_cost px pa pg pd ph fine acc large entry
    (tick_length (side := side) (positive := positive) px pa pk pd rfl) mesh.missing_bound)

end SquarePacking.WastedSpace.SharpWaste.Gap
