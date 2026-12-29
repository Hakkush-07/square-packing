module

public import SquarePacking.Deficiency.PhysicalWindows.Penalty
public import SquarePacking.WastedSpace.SharpWaste.Spans.Retained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining a margin for the short steps

Use the usual long grid. Require the retained-window test also on
the interval enlarged by two short widths to the left. The grid
is then covered by the same selection theorem at the larger scale. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

open Spans

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r U : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}

structure Grid (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (r W U M e α β K J A ρ ξ D h γ : ℝ) (S : Finset ℤ)
    (Q : ↥S → Tube P.pinwheelCompletion δ) : Prop where
  retained : ∀ i : ↥S, Retained P.pinwheelCompletion d F r M e α β
    (edge W i) (edge W (i.val + 1))
  enlarged : ∀ i : ↥S, Retained P.pinwheelCompletion d F r M e α β
    (edge W i - 2 * U) (edge W (i.val + 1))
  tube : ∀ i : ↥S, LongTube F (edge W i) (edge W (i.val + 1)) r K J A ρ ξ D h γ (Q i)
  parallel : Parallel Q
  cover : ∀ t ∈ Icc s r, ∀ y ∈ Icc 0 L, ∀ z, F.position t z = y →
    (∀ a b, z ∈ Icc a b → b - a ≤ W + 2 * U →
      Retained P.pinwheelCompletion d F r M e α β a b) → ∃ i, y ∈ closedStrip (Q i) t

theorem long_grid (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -1) (time : s + 2 ≤ r) (data : Launch K J A ρ ξ D h γ β W δ)
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (pu : 0 < U) (M e α : ℝ) :
    ∃ (S : Finset ℤ) (Q : ↥S → Tube P.pinwheelCompletion δ),
      Grid F r W U M e α β K J A ρ ξ D h γ S Q := by
  classical
  obtain ⟨_, _, flow⟩ := packing_flow
  have cv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  obtain ⟨I, all⟩ := finite_grid F cv data.size L r
  let keep := Retained P.pinwheelCompletion d F r M e α β
  let S := I.filter fun i => keep (edge W i) (edge W (i + 1)) ∧
    keep (edge W i - 2 * U) (edge W (i + 1))
  have ret (i : ↥S) := (Finset.mem_filter.mp i.property).2
  choose Q good using fun i : ↥S =>
    retained_tube hl hp hs start time data (cell_width W i) (ret i).1
  refine ⟨S, Q, fun i => (ret i).1, fun i => (ret i).2, good, grid_parallel data.size good, ?_⟩
  intro t ht y hy z eq test
  obtain ⟨i, hi, hz⟩ := all t ht z (eq.symm ▸ hy)
  have h := cell_width W i
  have main := test _ _ hz (by linarith)
  have extra := test (edge W i - 2 * U) (edge W (i + 1)) ⟨by linarith [hz.1], hz.2⟩
    (by linarith)
  let j : ↥S := ⟨i, Finset.mem_filter.mpr ⟨hi, main, extra⟩⟩
  refine ⟨j, ?_⟩
  rw [closedStrip, (good j).pos, (good j).left, (good j).right, ← eq]
  exact ⟨(F.strictMono_position t).monotone hz.1, (F.strictMono_position t).monotone hz.2⟩

variable {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ}

theorem Grid.clearance (G : Grid F r W U M e α β K J A ρ ξ D h γ S Q)
    (small : 2 * β ≤ U) (i : ↥S) {t : ℝ} (ht : t ∈ Icc s r) :
    (Q i).F.position t ((Q i).a - 2 * U) + U ≤ (Q i).F.position t (Q i).a := by
  rw [(G.tube i).pos, (G.tube i).left]
  linarith only [small, (abs_le.mp ((G.retained i).2.2.1 t ht)).2,
    (abs_le.mp ((G.enlarged i).2.2.1 t ht)).1]

end SquarePacking.Deficiency.PhysicalWindows
