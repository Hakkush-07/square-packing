module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The retained long family in a single direction

A grid index belongs to the family exactly when its closed
entering interval passes the retention test. Coverage holds on
each section, with its own exceptional set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}

def closedStrip {ι : Type} {tile : ι → UnitSquare} (Q : Tube tile δ) (t : ℝ) :=
  Icc (Q.F.position t Q.a) (Q.F.position t Q.b)

structure LongGrid (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (r W M e α β K J A ρ ξ D h γ : ℝ) (S : Finset ℤ)
    (Q : ↥S → Tube P.pinwheelCompletion δ) : Prop where
  retained : ∀ i : ↥S, Retained P.pinwheelCompletion d F r M e α β
    (edge W i) (edge W (i.val + 1))
  tube : ∀ i : ↥S, LongTube F (edge W i) (edge W (i.val + 1)) r K J A ρ ξ D h γ (Q i)
  parallel : Parallel Q
  cover : ∀ t ∈ Icc s r, ∀ y ∈ Icc 0 L, ∀ z, F.position t z = y →
    (∀ a b, z ∈ Icc a b → b - a ≤ W →
      Retained P.pinwheelCompletion d F r M e α β a b) → ∃ i, y ∈ closedStrip (Q i) t

variable {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ}

theorem grid_parallel (pw : 0 < W)
    (tubes : ∀ i : ↥S, LongTube F (edge W i) (edge W (i.val + 1)) r K J A ρ ξ D h γ (Q i)) :
    Parallel Q := by
  intro i j _ p x y
  have place (k : ↥S) (z : p ∈ (Q k).region) :
      p.1 ∈ Ioo (F.position p.2 (edge W k)) (F.position p.2 (edge W (k.val + 1))) := by
    rw [← (tubes k).left,← (tubes k).right,← (tubes k).pos]
    exact z.2.2
  have o (a b : ↥S) (u : p ∈ (Q a).region) (v : p ∈ (Q b).region) :
      ¬ a.val < b.val := fun lt => not_lt_of_ge
    ((F.strictMono_position p.2).monotone (edge_order pw lt))
    ((place b v).1.trans (place a u).2)
  exact Subtype.ext (le_antisymm (le_of_not_gt (o j i y x)) (le_of_not_gt (o i j x y)))

theorem retained_grid (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -1) (time : s + 2 ≤ r) (data : Launch K J A ρ ξ D h γ β W δ)
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (M e α : ℝ) :
    ∃ (S : Finset ℤ) (Q : ↥S → Tube P.pinwheelCompletion δ),
      LongGrid F r W M e α β K J A ρ ξ D h γ S Q := by
  classical
  obtain ⟨_,_,flow⟩ := packing_flow
  have cv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  obtain ⟨I,all⟩ := finite_grid F cv data.size L r
  let keep (i : ℤ) := Retained P.pinwheelCompletion d F r M e α β
    (edge W i) (edge W (i + 1))
  let S := I.filter keep
  have ret (i : ↥S) : keep i := (Finset.mem_filter.mp i.property).2
  choose Q good using fun i : ↥S =>
    retained_tube hl hp hs start time data (cell_width W i) (ret i)
  refine ⟨S,Q,ret,good,grid_parallel data.size good,?_⟩
  intro t ht y hy z eq test
  obtain ⟨i,hi,hz⟩ := all t ht z (eq.symm ▸ hy)
  let j : ↥S := ⟨i,Finset.mem_filter.mpr ⟨hi,test _ _ hz (cell_width W i).le⟩⟩
  refine ⟨j,?_⟩
  rw [closedStrip,(good j).pos,(good j).left,(good j).right,← eq]
  exact ⟨(F.strictMono_position t).monotone hz.1,(F.strictMono_position t).monotone hz.2⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
