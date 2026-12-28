module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceAllowance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The width gained during all gaps -/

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

/-- New high width in the arrival coordinates, before any window trim. -/
def newHigh (i : ℕ) :=
  (Msh.intervals (i+1)).run side \ (Msh.intervals i).pull (f true).flow (f false).flow
    (Msh.labelsAt (i+1)) (Msh.labelsAt i) side

theorem newHigh_bound (pair : TransversePair (f true).flow (f false).flow) (i : ℕ) :
    volume (Msh.newHigh i) ≤ Msh.incoming i (i+1) := by
  have meas : MeasurableSet (Msh.newHigh i) :=
    ((Msh.intervals _).interval side).measurableSet.diff
      ((Msh.intervals _).pull_interval pair _ _ side).measurableSet
  apply (pair.mass_bounds (Msh.labelsAt (i+1)) meas pair.symm.slow).1.trans
  have eq : leafX (f true).flow (f false).flow (Msh.labelsAt (i+1)) ⁻¹' Msh.newHigh i =
      Msh.onSide (i+1) \ Msh.onSide i := by
    ext t
    simp only [newHigh,mem_preimage,Set.mem_sdiff,Snapshot.pull,carryX,Function.comp_apply,
      pair.leaf_label,onSide,Snapshot.labels]
    rfl
  rw [leafMass,eq]
  exact Msh.incoming_bound pair (Nat.le_succ _)

/-- At untimed steps the ledger charges the entire gain. There is no
ordinary allowance per gap, even when a gap spans many absent lines. -/
theorem gap_gains (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pk : 0 < stride) (pd : 0 < d) (sb : b ≤ 1)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2)
    (pp : 0 < p) (small : p ≤ π) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24)) :
    (∑ i ∈ Msh.gaps, volume (Msh.newHigh i)) ≤
      ENNReal.ofReal ((128 * S + 1) * b ^ 3 * x ^ 24) := by
  let K := ENNReal.ofReal (1 - cos p)
  let c := Msh.labelsAt
  let Z := fun i => ∫⁻ z, leafFlux (f true).flow (f false).flow (c i) (c (i + 1)) z
  have flow := pair.leaf_flux_sum (separated_chain Msh.ordered Msh.gaps)
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have cost := (Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)).1
  have inc : Msh.gaps ⊆ Msh.mesh.indices := Msh.actual.1.symm ▸ Finset.sdiff_subset
  have step (i) (hi : i ∈ Msh.gaps) : K * volume (Msh.newHigh i) ≤
      ENNReal.ofReal (Msh.mesh.step i).cost + K * Z i := by
    have fin : Z i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (((Finset.single_le_sum (f := Z) (fun _ _ => zero_le) hi).trans flow).trans flux)
    have none : (Msh.mesh.step i).turn = Option.none := by
      cases h : (Msh.mesh.step i).turn with
      | none => rfl
      | some n =>
        exact ((Finset.mem_sdiff.mp hi).2
          (((Msh.actual.2.1 i).2.2).mp (Option.isSome_iff_exists.mpr ⟨n,h⟩))).elim
    apply (mul_le_mul_right (Msh.newHigh_bound pair i) K).trans
    rw [incoming,Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add,
      mul_add]
    rw [show K = ENNReal.ofReal (1 - cos p) from rfl,Msh.gain_eq pair i fin,
      Step.cost,none]
  apply withdrawal_scale pa px ps pb pp small tilt _ flux
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Msh.mesh.step i).nonneg)]
  exact add_le_add (ENNReal.ofReal_le_ofReal
    ((Finset.sum_le_sum_of_subset_of_nonneg inc
      (fun i _ _ => (Msh.mesh.step i).nonneg)).trans cost)) (mul_le_mul_right flow K)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
