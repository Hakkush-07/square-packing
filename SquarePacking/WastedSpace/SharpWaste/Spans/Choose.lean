module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JointBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose an anchor on every eligible lifetime of sufficient duration

The selected points need not depend measurably on the packing. On one
board there are only finitely many lifetimes.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {Y : Batch e N} {S : Finset Life} {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ}

def touches {v : Point → ℝ} (F : TransverseFlow v s) (z : Life) (x : Point) :=
  x.2 ∈ Icc z.piece.born z.stop ∧
    x.1 ∈ Icc (F.position x.2 z.piece.left) (F.position x.2 z.piece.right)

structure Anchored (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (good : Point → Prop) (slope : Point → ℝ) : Prop where
  chosen : ∀ z, z ∈ f.chosen ↔ z ∈ f.lives ∧ z.piece.born + 5 ≤ z.stop ∧
    ∃ x, good x ∧ touches f.flow z x
  anchor : ∀ i : ↥f.chosen, ∃ x, good x ∧ touches f.flow i.val x ∧
    ShortTube f.flow i.val.piece.left i.val.piece.right i.val.piece.born i.val.stop
      x.2 (slope x) K J A ρ ξ D h γ (e * U) k e (f.short i)

theorem choose_family (schedule : BoardSchedule F r U Y S)
    (grid : LongGrid F r W M e α β K J A ρ ξ D h γ I Q)
    (cover : Covers Q s r L Z) (good : Point → Prop) (slope : Point → ℝ)
    (launch : ∀ z ∈ S, z.piece.born + 5 ≤ z.stop → ∀ x, good x → touches F z x →
      ∃ T, ShortTube F z.piece.left z.piece.right z.piece.born z.stop x.2 (slope x)
        K J A ρ ξ D h γ (e * U) k e T ∧
        (-3 * U ≤ T.a ∧ T.b ≤ L + 3 * U) ∧ ∀ j, Disjoint T.region (Q j).region) :
    ∃ f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z,
      f.flow = F ∧ f.batch = Y ∧ f.lives = S ∧ Anchored f good slope := by
  classical
  let V := S.filter fun z => z.piece.born + 5 ≤ z.stop ∧ ∃ x, good x ∧ touches F z x
  have at_point (i : ↥V) : ∃ x, good x ∧ touches F i.val x :=
    (Finset.mem_filter.mp i.property).2.2
  choose point valid hit using at_point
  have dur (i : ↥V) : i.val.piece.born + 5 ≤ i.val.stop :=
    (Finset.mem_filter.mp i.property).2.1
  have sub : V ⊆ S := Finset.filter_subset ..
  choose short tube pad away using fun i : ↥V =>
    launch i.val (sub i.property) (dur i) (point i) (valid i) (hit i)
  let f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z :=
    ⟨F,Y,S,schedule,I,Q,grid,cover,V,sub,short,dur,fun i => ⟨_,_,tube i⟩,pad,away⟩
  exact ⟨f,rfl,rfl,rfl,fun z => Finset.mem_filter,fun i => ⟨_,valid i,hit i,tube i⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
