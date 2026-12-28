module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingLabels
import Mathlib.Tactic.Linarith

/-! # One family of strips for the maximal gaps of the sampled mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)


namespace BandMesh

def gapStart (i : ℕ) := min (Msh.labelsAt i) (Msh.labelsAt (i + 1))
def gapEnd (i : ℕ) := max (Msh.labelsAt i) (Msh.labelsAt (i + 1))

theorem gap_thin {D' : ℝ → ℝ} {h' θ : ℝ}
    (budget : EntryBudget P.pinwheelCompletion δ .horizontal (f false).flow r D')
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc s r) (nh : 0 ≤ h')
    (small : g * |stride * v| * Msh.missing.card + (∫ z, D' z) +
      Msh.missing.card * (2 * (h' + 20) * x ^ 12) ≤ θ / 2 * x ^ 24) :
    Thin Msh.gaps Msh.gapStart Msh.gapEnd x h' θ := by
  have wid := separated_widths budget pair.other hy (separated_chain Msh.ordered Msh.gaps)
  have eq (i : ℕ) : (f false).flow.position y (Msh.labelsAt i) = Msh.heights i :=
    (f false).flow.position_label (Msh.heights i,y)
  simp_rw [eq] at wid
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at wid
  have cost : 0 ≤ ∫ z, D' z := integral_nonneg budget.nonneg
  apply le_trans _ (ENNReal.ofReal_le_ofReal small)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) cost,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact add_le_add (wid.trans (add_le_add (ENNReal.ofReal_le_ofReal Msh.gap_height) le_rfl))
    (mul_le_mul_left (Nat.cast_le.mpr Msh.gap_count) _)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
