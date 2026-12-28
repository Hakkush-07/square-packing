module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BinaryTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.ExpansionBudget
import Mathlib.Tactic.Linarith

/-! # Charging the running-union phase prediction to the history on the same mesh -/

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

open scoped Interval

namespace BandMesh

def predictedTurns (β d : ℝ) (i : ℕ) (z : ℝ) :=
  let F := (f true).flow
  let G := (f false).flow
  let a := Msh.labelsAt i
  let c := Msh.labelsAt (i + 1)
  let pred := (Msh.nodes.running Msh.onSide i).indicator (fun _ => (1 : ℝ)) z
  leafTurns F G (phaseSource P β d) a c z +
    (1 - cos β) * ((leafTime F G c z - leafTime F G a z) * pred)

def usableTurn (i : ℕ) (z : ℝ) :=
  let F := (f true).flow
  let G := (f false).flow
  let a := Msh.labelsAt i
  let c := Msh.labelsAt (i + 1)
  leafX F G (Msh.firstLabel i) z ∈ insideSpan L y side ∧
    z ∉ changedSpan F G L y (Msh.firstLabel i) a ∧
    ∀ t ∈ uIoc (leafTime F G a z) (leafTime F G c z), F.sectionPath z t ∈ rect L L

def turnError (β d : ℝ) :=
  let F := (f true).flow
  let G := (f false).flow
  (∑ i ∈ Msh.growth, ∫⁻ z, {z | Msh.usableTurn i z}.indicator (fun z =>
    leafJac F G (Msh.firstLabel i) z *
      ENNReal.ofReal |leafTurns F G (binarySource P β d) (Msh.labelsAt i)
        (Msh.labelsAt (i + 1)) z - Msh.predictedTurns β d i z|) z)

/-- The sum is over the actual steps on growth blocks. No separation
or regularity of the fronts is used to replace the raw occupation.
The labels excluded here must be accounted for when choosing tests. -/
theorem predicted_turns {β d : ℝ} (eq : |β| = p) (hl : 0 ≤ L)
    (pd : 0 < d) (cap : d ≤ π / 8) :
    Msh.turnError β d ≤
      ENNReal.ofReal (1 - cos p) * Msh.expanding := by
  let F := (f true).flow
  let G := (f false).flow
  dsimp only [turnError]
  rw [expanding,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let V := {z | Msh.usableTurn i z}
  let U := Msh.nodes.running Msh.onSide i
  let J := unionFlight P .vertical p F G y side (Msh.firstLabel i) (Msh.labelsAt i)
    (Msh.labelsAt (i + 1)) U
  change _ ≤ ENNReal.ofReal (1 - cos p) * ∫⁻ z, J z
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ V
  · rw [indicator_of_mem hz]
    obtain ⟨keep,same,inside⟩ := hz
    have ok := union_turns (P := P) (γ := β) (U := U) hl pd cap keep same inside
    dsimp only at ok
    rw [eq,show cos β = cos p by rw [← eq,cos_abs] ] at ok
    unfold predictedTurns
    rw [show cos β = cos p by rw [← eq,cos_abs] ]
    exact ok
  rw [indicator_of_notMem hz]
  exact zero_le

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
