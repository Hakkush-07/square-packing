module

public import SquarePacking.WastedSpace.SharpWaste.Spans.BoardSchedule
public import SquarePacking.WastedSpace.SharpWaste.Spans.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long and restarted tubes in one direction

The index of a restarted tube is a lifetime in the full board schedule.
Selection changes the index set, never the walls of the selected life.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

structure Family {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (d : TransportDirection)
    (s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ) where
  flow : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s
  batch : Batch e N
  lives : Finset Life
  schedule : BoardSchedule flow r U batch lives
  grid : Finset ℤ
  large : ↥grid → Tube P.pinwheelCompletion δ
  retained : LongGrid flow r W M e α β K J A ρ ξ D h γ grid large
  cover : Covers large s r L Z
  chosen : Finset Life
  sub : chosen ⊆ lives
  short : ↥chosen → Tube P.pinwheelCompletion δ
  duration : ∀ i : ↥chosen, i.val.piece.born + 5 ≤ i.val.stop
  launch : ∀ i : ↥chosen, ∃ t σ, ShortTube flow i.val.piece.left i.val.piece.right
    i.val.piece.born i.val.stop t σ K J A ρ ξ D h γ (e * U) k e (short i)
  pad : ∀ i, -3 * U ≤ (short i).a ∧ (short i).b ≤ L + 3 * U
  apart : ∀ i j, Disjoint (short i).region (large j).region

namespace Family

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)

abbrev Index := ↥f.grid ⊕ ↥f.chosen

def tube : f.Index → Tube P.pinwheelCompletion δ := Sum.elim f.large f.short

def retainedIndex : f.Index → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem axis (i : f.Index) : (f.tube i).d = d := by
  cases i with
  | inl i => exact (f.retained.tube i).axis
  | inr i => obtain ⟨_,_,t⟩ := f.launch i; exact t.axis

theorem track (i : ↥f.chosen) : Tracks f.batch.D d (f.short i) i.val := by
  obtain ⟨_,_,t⟩ := f.launch i
  exact t.tracks f.schedule.fit

theorem parallel : Parallel f.tube := by
  have dis : Parallel f.short := tracked_parallel f.schedule.data.separate
    (Set.embeddingOfSubset _ _ (show (↑f.chosen : Set Life) ⊆ f.lives from f.sub)) f.track
  rintro (i | i) (j | j) axis p u v
  · exact congrArg Sum.inl (f.retained.parallel i j axis p u v)
  · exact (disjoint_left.mp (f.apart j i) v u).elim
  · exact (disjoint_left.mp (f.apart i j) u v).elim
  exact congrArg Sum.inr (dis i j axis p u v)

theorem scaled (i : f.Index) : ∃ q B, (f.tube i).Scaled q K J A ρ ξ D h B := by
  cases i with
  | inl i => exact ⟨_,_,(f.retained.tube i).scaled⟩
  | inr i =>
    obtain ⟨_,_,t⟩ := f.launch i
    exact ⟨_,_,t.scaled.choose_spec⟩

theorem room (time : s + 5 ≤ r) (i : f.Index) : (f.tube i).l + 5 ≤ (f.tube i).r := by
  cases i with
  | inl i =>
    change (f.large i).l + 5 ≤ (f.large i).r
    rw [(f.retained.tube i).start,(f.retained.tube i).stop]; exact time
  | inr i =>
    change (f.short i).l + 5 ≤ (f.short i).r
    rw [(f.track i).start,(f.track i).stop]; exact f.duration i

end Family

end SquarePacking.WastedSpace.SharpWaste.Spans
