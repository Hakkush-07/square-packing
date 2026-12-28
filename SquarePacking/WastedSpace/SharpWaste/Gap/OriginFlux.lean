module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockOrigin
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanErrors
import Mathlib.Tactic.Linarith

/-! # Summed distortion when pulling steps back to the first leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n N : ℕ} {X : Finset ℕ} {c : ℕ → ℝ}

theorem origin_flux (pair : TransversePair F G)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c) (pn : 0 < N) :
    (∑ i ∈ C.steps (stepStarts n N X), ∫⁻ l,
      leafFlux F G (c (C.origin i)) (c (C.node i)) l) ≤ N * ∫⁻ t, lineFlux v t := by
  let S := C.steps (stepStarts n N X)
  have map : MapsTo (fun i => C.node i % N) (S : Set ℕ) (Finset.range N : Set ℕ) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pn)
  rw [← Finset.sum_fiberwise_of_maps_to map]
  exact (Finset.sum_le_sum (fun k _ => pair.leaf_flux_sum
    (C.origin_separated ord k))).trans_eq (by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

/-- Arbitrary measurable tests, including the gained and withdrawn
sets and their unions. The labels need no lower bound on their mass. -/
theorem origin_transport (pair : TransversePair F G)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c)
    (pn : 0 < N) (U : ℕ → Set ℝ) :
    let I := C.steps (stepStarts n N X)
    let mass := fun (a : ℕ → ℕ) => ∑ i ∈ I, ∫⁻ l in U i, leafJac F G (c (a i)) l
    let fee := N * ∫⁻ t, lineFlux v t
    mass C.origin ≤ mass C.node + fee ∧ mass C.node ≤ mass C.origin + fee := by
  intro I mass fee
  have f := origin_flux pair C ord pn
  constructor
  · apply (Finset.sum_le_sum (s := I) fun i _ => pair.transport_cost (c (C.origin i))
      (c (C.node i)) (U i)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl f
  apply (Finset.sum_le_sum (s := I) fun i _ => pair.transport_cost (c (C.node i))
    (c (C.origin i)) (U i)).trans
  rw [Finset.sum_add_distrib]
  simp only [leafFlux,stepFlux,uIoc_comm (leafTime F G (c (C.node _)) _)]
  exact add_le_add le_rfl f

end SquarePacking.WastedSpace.SharpWaste.Gap
