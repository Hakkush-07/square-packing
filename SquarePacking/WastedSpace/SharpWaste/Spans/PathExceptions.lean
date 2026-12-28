module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SafeMarginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coverage and regularity for actual trajectories

Delete the finitely many vertical or horizontal cell walls on the
sampled section. Every remaining point lies in an open label cell,
and its path stays in that same retained tube.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}

def OnGrid (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (y z : ℝ) := ∃ i : ↥f.grid, f.flow.label (z,y) ∈ labels W i

theorem path_cover (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    {y : ℝ} (hy : y ∈ Icc s r) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal Z ∧
      ∀ z ∈ Icc 0 L, z ∉ X → OnGrid f y z := by
  obtain ⟨Y,cost,get⟩ := f.cover y hy
  let W' := Set.range fun i : ℤ => f.flow.position y (edge W i)
  have count : W'.Countable := countable_range _
  refine ⟨toMeasurable volume Y ∪ W',(measurableSet_toMeasurable ..).union
    count.measurableSet,(measure_union_le ..).trans ?_,?_⟩
  · rwa [count.measure_zero volume,add_zero,measure_toMeasurable]
  intro z hz out
  obtain ⟨i,hi⟩ := get z hz fun m => out (.inl (subset_toMeasurable volume Y m))
  have a := f.retained.tube i
  rw [closedStrip,a.left,a.right,a.pos] at hi
  have ne (j : ℤ) : f.flow.position y (edge W j) ≠ z := fun e => out (.inr ⟨j,e⟩)
  have lo := lt_of_le_of_ne hi.1 (ne _)
  have up := lt_of_le_of_ne hi.2 (ne _).symm
  have dz : f.flow.position y (f.flow.label (z,y)) = z := f.flow.position_label (z,y)
  refine ⟨i,?_,?_⟩
  · apply (f.flow.strictMono_position y).lt_iff_lt.mp
    rwa [dz]
  apply (f.flow.strictMono_position y).lt_iff_lt.mp
  rwa [dz]

def lostWidth (E H B p Z : ℝ) := E / H + 2 * (2 * p) * E / B + E + Z

theorem path_exceptions {y p H B E : ℝ} {cost : ℝ → ℝ}
    (budget : EntryBudget P.pinwheelCompletion δ d f.flow r cost)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc s r) (pp : 0 < p) (pb : 0 < B) (pH : 0 < H)
    (nz : 0 ≤ Z) (mass : (∫ z, cost z) ≤ E) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (lostWidth E H B p Z) ∧
      ∀ z ∈ Icc 0 L, z ∉ X → Safe f.flow cost y p H B z ∧ OnGrid f y z := by
  obtain ⟨Y,my,cy,safe⟩ := safe_exclusion budget hv hy pp pb pH mass
  obtain ⟨U,mu,cu,ok⟩ := path_cover f hy
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans mass
  refine ⟨Y ∪ U,my.union mu,(measure_union_le ..).trans ((add_le_add cy cu).trans ?_),?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) nz]
    exact le_rfl
  exact fun z hz m => ⟨safe _ fun u => m (.inl u),ok _ hz fun u => m (.inr u)⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
