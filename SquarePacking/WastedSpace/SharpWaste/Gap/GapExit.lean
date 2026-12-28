module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Survivors
public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockWithdrawals
public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The initial high part of a returning window across a missing strip -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open scoped Interval

variable {pad w radius err W β : ℝ} {k' : ℕ}

/-- High readings at the initial section that are absent on the final one,
measured before transport. -/
def gapExit (i : ℕ) :=
  (Msh.intervals i).run side \ (Msh.intervals (i+1)).pull (f true).flow (f false).flow
    (Msh.labelsAt i) (Msh.labelsAt (i+1)) side

theorem gapExit_width (pair : TransversePair (f true).flow (f false).flow) (i : ℕ) :
    volume (Msh.gapExit i) ≤
      ∫⁻ z in deletions Msh.onSide i, leafJac (f true).flow (f false).flow (Msh.labelsAt i) z := by
  have m : MeasurableSet (Msh.gapExit i) :=
    ((Msh.intervals i).interval side).measurableSet.diff
      ((Msh.intervals (i+1)).pull_interval pair _ _ side).measurableSet
  apply (pair.mass_bounds (Msh.labelsAt i) m pair.symm.slow).1.trans
  have eq : leafX (f true).flow (f false).flow (Msh.labelsAt i) ⁻¹' Msh.gapExit i =
      deletions Msh.onSide i := by
    ext z
    simp only [gapExit,mem_preimage,deletions,Set.mem_sdiff,Snapshot.pull,carryX,
      Function.comp_apply,pair.leaf_label,onSide,Snapshot.labels]
    rfl
  rw [leafMass,eq]

theorem gapExit_budget (pair : TransversePair (f true).flow (f false).flow) :
    let T := a / x ^ 12 * (S * x ^ 24)
    ENNReal.ofReal (1 - cos p) * (∑ i ∈ Msh.gaps, volume (Msh.gapExit i)) ≤
      ENNReal.ofReal (T + b ^ 3 * T) := by
  intro T
  have sub : Msh.gaps ⊆ Msh.mesh.indices := fun _ hi =>
    Msh.actual.1.symm ▸ (Finset.mem_sdiff.mp hi).1
  apply (mul_le_mul_right (Finset.sum_le_sum fun i _ => Msh.gapExit_width pair i) _).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_congr rfl (fun i _ => Msh.drop_eq pair i)).le.trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Msh.mesh.step i).deleted)]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => (Msh.mesh.step i).deleted)).trans Msh.mesh.drops)

/-- Only points that actually leave the high interval need an exceptional
initial reading. There is no enlargement at the individual window ends. -/
theorem gapExit_start (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L) (i : ℕ) (w : ℝ) :
    windowPoints w (Msh.endOff pad w i (i + 1)) ⊆ Msh.offSection i ∪ Msh.gapExit i := by
  intro z hz
  let F := (f true).flow
  let G := (f false).flow
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have pos := (Msh.endOff_ends ready hl hs eq shape hy i (i+1) w).1 hz
  have out := disjoint_left.mp (Msh.endOff_disjoint pad w i (i+1)) hz
  apply or_iff_not_imp_left.mpr
  intro hit
  have inRun : z ∈ (Msh.intervals i).run false ∪ (Msh.intervals i).run true :=
    Classical.byContradiction fun h => hit ⟨pos,h⟩
  have path := Msh.endOff_path ready hl hs eq shape hy i (i+1) w
    (crossingLabel G F (Msh.labelsAt i) z) (by rwa [pair.leaf_inverse]) _ left_mem_uIcc
  have inside := path.2
  rw [pair.along,pair.leaf_inverse] at inside
  refine ⟨?_,out⟩
  cases side
  · change z ∈ Ioo 0 y at inside
    exact inRun.resolve_right fun h => inside.2.not_ge ((Msh.intervals i).above h).1
  change z ∈ Ioo y L at inside
  exact inRun.resolve_left fun h => inside.1.not_ge ((Msh.intervals i).below h).2

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
