module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockWidths
public import SquarePacking.WastedSpace.SharpWaste.Gap.CutMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding changes of span in the first coordinates of a block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n N : ℕ} {X : Finset ℕ} {c : ℕ → ℝ}

theorem origin_crossings (pair : TransversePair F G)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c) (pn : 0 < N) (x : ℝ) :
    (∑ i ∈ C.steps (stepStarts n N X), ∫⁻ l in crossingSet F G x (c (C.origin i)) (c (C.node i)),
      leafJac F G (c (C.origin i)) l) ≤ N * (8 * ∫⁻ t, lineFlux v t) := by
  let S := C.steps (stepStarts n N X)
  have map : MapsTo (fun i => C.node i % N) (S : Set ℕ) (Finset.range N : Set ℕ) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pn)
  rw [← Finset.sum_fiberwise_of_maps_to map]
  exact (Finset.sum_le_sum (fun k _ => pair.crossings speed
    (C.origin_separated ord k) x)).trans_eq (by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

/-- Endpoints on the walls or the cut are included. -/
def changedSpan (F : TransverseFlow v s) (G : TransverseFlow w r) (L y a b : ℝ) :=
  crossingSet F G 0 a b ∪ crossingSet F G y a b ∪ crossingSet F G L a b

theorem span_charge (pair : TransversePair F G)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c) (pn : 0 < N) (L y : ℝ) :
    (∑ i ∈ C.steps (stepStarts n N X), ∫⁻ l in changedSpan F G L y (c (C.origin i)) (c (C.node i)),
      leafJac F G (c (C.origin i)) l) ≤ 24 * N * ∫⁻ t, lineFlux v t := by
  refine (Finset.sum_le_sum fun i _ =>
    (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have cost := origin_crossings pair speed C ord pn
  exact (add_le_add (add_le_add (cost 0) (cost y)) (cost L)).trans_eq (by ring)

def insideSpan (L y : ℝ) (side : Bool) :=
  if side then Ioo y L else Ioo 0 y

theorem same_span {L y a b l : ℝ} {side : Bool} (first : leafX F G a l ∈ insideSpan L y side)
    (ok : l ∉ changedSpan F G L y a b) : leafX F G b l ∈ insideSpan L y side := by
  have left : (0 : ℝ) ∉ uIcc (leafX F G a l) (leafX F G b l) := fun m => ok (.inl (.inl m))
  have mid : y ∉ uIcc (leafX F G a l) (leafX F G b l) := fun m => ok (.inl (.inr m))
  have right : L ∉ uIcc (leafX F G a l) (leafX F G b l) := fun m => ok (.inr m)
  cases side
  · change leafX F G a l ∈ Ioo 0 y at first
    exact ⟨lt_of_not_ge fun h => left (mem_uIcc.mpr (.inr ⟨h,first.1.le⟩)),
      lt_of_not_ge fun h => mid (mem_uIcc.mpr (.inl ⟨first.2.le,h⟩))⟩
  change leafX F G a l ∈ Ioo y L at first
  exact ⟨lt_of_not_ge fun h => mid (mem_uIcc.mpr (.inr ⟨h,first.1.le⟩)),
    lt_of_not_ge fun h => right (mem_uIcc.mpr (.inl ⟨first.2.le,h⟩))⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
