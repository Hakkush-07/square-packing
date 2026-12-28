module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockHistory
public import SquarePacking.WastedSpace.SharpWaste.Gap.GrowthCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging growth-block withdrawals to the measured mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R j side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)

namespace BandMesh

def growth := Msh.nodes.growth Msh.mesh.jumps

def onSide (i : ℕ) :=
  (Msh.intervals i).labels (f (!j)).flow (f j).flow (Msh.labelsAt i) side

theorem ordinary {i : ℕ} (hi : i ∈ Msh.growth) :
    i ∈ Msh.timed ∧ i ∈ Msh.mesh.indices ∧ (Msh.mesh.step i).turn = some 0 := by
  classical
  obtain ⟨timed,out⟩ := Finset.mem_sdiff.mp hi
  have ix := (Finset.mem_filter.mp timed).1
  refine ⟨timed,Msh.actual.1.symm ▸ ix,?_⟩
  have some' := ((Msh.actual.2.1 i).2.2).mpr timed
  obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp some'
  by_cases nz : n = 0
  · rwa [nz] at eq
  have jump : i ∈ Msh.mesh.jumps := by
    rw [Msh.actual.2.2.1]
    exact Finset.mem_filter.mpr ⟨ix,n,eq,nz⟩
  exact (out (Finset.mem_biUnion.mpr ⟨i,jump,Msh.nodes.group_self timed⟩)).elim

theorem drop_eq (pair : TransversePair (f (!j)).flow (f j).flow)
    (i : ℕ) :
    ENNReal.ofReal (1 - cos p) * (∫⁻ l in deletions Msh.onSide i,
      leafJac (f (!j)).flow (f j).flow (Msh.labelsAt i) l) =
        ENNReal.ofReal (Msh.mesh.step i).drop := by
  let F := (f (!j)).flow
  let G := (f j).flow
  let U := (Msh.intervals i).run side
  let D := dropMass F G (Msh.intervals i) (Msh.intervals (i + 1)) (Msh.labelsAt i)
    (Msh.labelsAt (i + 1)) side
  have fin : volume U ≠ ∞ := by
    cases side
    · exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals i).below)
    exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals i).above)
  have valid : D ≠ ∞ := by
    have sub : D ≤ leafMass F G (Msh.labelsAt i) U := lintegral_mono_set sdiff_subset
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) fin)
      (sub.trans (pair.mass_upper _ ((Msh.intervals i).interval side).measurableSet))
  rw [(Msh.actual.2.1 i).2.1,ENNReal.ofReal_mul (sub_nonneg.mpr (cos_le_one p))]
  exact congrArg (ENNReal.ofReal (1 - cos p) * ·) (ENNReal.ofReal_toReal valid).symm

theorem drop_paid (pair : TransversePair (f (!j)).flow (f j).flow)
    {i : ℕ} (hi : i ∈ Msh.growth) :
    ENNReal.ofReal (1 - cos p) * (∫⁻ l in deletions Msh.onSide i,
      leafJac (f (!j)).flow (f j).flow (Msh.labelsAt i) l) =
        ENNReal.ofReal (Msh.mesh.step i).cost := by
  rw [Msh.drop_eq pair i]
  simp [Step.cost,(Msh.ordinary hi).2.2]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
