module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BetweenLeaves
import Mathlib.Tactic.Linarith

/-! # Summing phase variation on the actual strips between retained nodes -/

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

def missingRegion (sign h' C : ℝ) :=
  {z : Point | ‖z‖ ≤ C ∧ sign * (z.2 - y) ≤ h' * x ^ 12} ∩
    strips (f false).flow Msh.gaps Msh.gapStart Msh.gapEnd (h' * x ^ 12)

theorem missing_measurable (sign h' C : ℝ) : MeasurableSet (Msh.missingRegion sign h' C) :=
  ((measurableSet_le measurable_id'.norm measurable_const).inter (measurableSet_le
    (measurable_const.mul (measurable_snd.sub_const y)) measurable_const)).inter
      (strips_measurable ..)

theorem missing_variation {β sign h' θ ε c : ℝ}
    (str : StripControl P (f false).flow x y sign h' θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x h' θ)
    (shape : PhaseAngles P δ σ β) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (ne : 0 ≤ ε) (size : |β| * x ^ 6 ≤ 2 * c) (C : ℝ) :
    phaseVariation (phaseSource P β δ) (Msh.missingRegion sign h' C) ≤
      ENNReal.ofReal (10 * c * ε * x ^ 12) :=
  str.phase shape hl hs ne size _ _ _ thin _ C (Msh.missing_measurable sign h' C)
    (fun _ hz => hz.1.1) (fun _ hz => hz.1.2) inter_subset_right

theorem missing_cover (pair : TransversePair (f true).flow (f false).flow)
    {sign h' C : ℝ} (nh : 0 ≤ h') {i : ℕ} (hi : i ∈ Msh.gaps) (z t : ℝ)
    (ht : t ∈ uIoc (leafTime (f true).flow (f false).flow (Msh.labelsAt i) z)
      (leafTime (f true).flow (f false).flow (Msh.labelsAt (i + 1)) z))
    (bound : ‖((f true).flow.sectionPath z t).swap‖ ≤ C)
    (outward : sign * ((f true).flow.position t z - y) ≤ h' * x ^ 12) :
    ((f true).flow.sectionPath z t).swap ∈ Msh.missingRegion sign h' C :=
  ⟨⟨bound,outward⟩,pair.in_strip hi Msh.labelsAt (fun j => Msh.labelsAt (j + 1))
    (show 0 ≤ h' * x ^ 12 by positivity) z t ht⟩

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
