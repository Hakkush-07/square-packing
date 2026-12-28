module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TestStarts
public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for all exclusions on the same coarse grid -/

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

theorem test_loss (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x)
    {w pad m : ℝ} (nt : 0 ≤ τ) (np : 0 ≤ pad) (nw : 0 ≤ w) (nm : 0 ≤ m)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) :
    let c := Msh.labelsAt
    let e := edge (f false).flow (velocity a x) pad (c i) (c (i + g))
    volume (Msh.blockRun i g \ Msh.blockRun i 0) ≤ volume (Msh.testStarts pad m w i) +
      (ENNReal.ofReal (2 * (e 0 + e L + e y) + (14 * w + 8 * m + 4 * (τ * x ^ 12))) +
        ∫⁻ z, leafFlux (f true).flow (f false).flow (c i) (c (i + g)) z) := by
  intro c e
  obtain ⟨U,mu,cost,good⟩ := Msh.terminal_exclusions hy nt nm nw (Msh.nodes.whole_block hi).1
  have ne (q) : 0 ≤ e q := by unfold e CoverGrid.edge height; positivity
  have windows : volume ((windowCut e w 0 ∪ windowCut e w L) ∪ windowCut e w y) ≤
      ENNReal.ofReal (2 * (e 0 + w)) + ENNReal.ofReal (2 * (e L + w)) +
        ENNReal.ofReal (2 * (e y + w)) := by
    rw [← windowCut_volume,← windowCut_volume,← windowCut_volume]
    exact (measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)
  have zones := (measure_union_le ..).trans (add_le_add
    (edgeZone_volume (Msh.blockRun i 0) nw) (edgeZone_volume (Msh.blockRun i g) nw))
  have pull := (carry_preimage_width pair (c i) (c (i + g)) mu).trans
    (add_le_add (mul_le_mul_right cost _) le_rfl)
  apply ((measure_mono (Msh.testStarts_cover pair hy na small slow np nw i good)).trans
    (measure_union_le ..)).trans
  refine add_le_add le_rfl ((measure_union_le ..).trans ?_)
  apply (add_le_add ((measure_union_le ..).trans (add_le_add windows zones)) pull).trans
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have e₀ := ne 0
  have eL := ne L
  have ey := ne y
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

/-- The complete transitions are disjoint steps of the coarse chain.
Discarding the terms at gaps can only decrease the cost. -/
theorem whole_edges {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts)
    {pad price : ℝ} (na : 0 ≤ velocity a x) (np : 0 ≤ pad) (q : ℝ)
    (edges :
      let C := Msh.nodes.coarse
      (∑ k ∈ Finset.range C.m, edge (f false).flow (velocity a x) pad
        (Msh.labelsAt (C.node k)) (Msh.labelsAt (C.node (k + 1))) q) ≤ price) :
    (∑ i ∈ I, edge (f false).flow (velocity a x) pad (Msh.labelsAt i)
      (Msh.labelsAt (i + g)) q) ≤ price := by
  let cost := fun i j => edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt j) q
  have ne (i j) : 0 ≤ cost i j := by unfold cost CoverGrid.edge height; positivity
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => ne i (i + g))).trans
  apply le_trans _ ((Msh.nodes.coarse_sum cost).symm.le.trans edges)
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ne i _)

theorem whole_flux (pair : TransversePair (f true).flow (f false).flow)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    (∑ i ∈ I, ∫⁻ z, leafFlux (f true).flow (f false).flow
      (Msh.labelsAt i) (Msh.labelsAt (i + g)) z) ≤ ∫⁻ z, lineFlux (returnVelocity P δ) z := by
  let C := Msh.nodes.coarse
  let cost := fun i j => ∫⁻ z, leafFlux (f true).flow (f false).flow
    (Msh.labelsAt i) (Msh.labelsAt j) z
  have ord : Monotone (Msh.labelsAt ∘ C.node) ∨ Antitone (Msh.labelsAt ∘ C.node) :=
    Msh.ordered.imp (fun h => h.comp C.mono) (fun h => h.comp_monotone C.mono)
  apply (Finset.sum_le_sum_of_subset (f := fun i => cost i (i + g)) sub).trans
  exact (le_self_add.trans_eq (Msh.nodes.coarse_sum cost).symm).trans
    (pair.leaf_flux_sum (separated_chain ord (Finset.range C.m)))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
