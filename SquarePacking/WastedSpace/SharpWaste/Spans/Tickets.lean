module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ReserveWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Match the starts and stops of lifetimes to event entries

Entries zero and one are stops. Every other index is a launch, even
if its piece as a value also occurred in the stopped pair.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {e N L : ℝ} {Y : Batch e N} {S : Finset Life}

abbrev Ledger (Y : Batch e N) (S : Finset Life) :=
  Lifetimes Y.D Y.s Y.a Y.b Y.initial Y.events S

def edgeSource (Y : Batch e N) (p : Restart.Piece) (side : Bool) :=
  ∃ ev ∈ Y.events, if side then p ∈ ev.replacements else p = ev.first ∨ p = ev.second

def slotPiece (Y : Batch e N) (i : Y.Slot) := (Y.events.get i.1).ends.get i.2

def slotSide (Y : Batch e N) (i : Y.Slot) := decide (2 ≤ i.2.val)

theorem source_slot {p : Restart.Piece} {side : Bool} (h : edgeSource Y p side) :
    ∃ i : Y.Slot, slotPiece Y i = p ∧ slotSide Y i = side := by
  obtain ⟨ev,mem,hs⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  cases side with
  | false =>
    change p = _ ∨ p = _ at hs
    rcases hs with rfl | rfl
    · exact ⟨⟨j,⟨0,by simp [Event.ends]⟩⟩,rfl,rfl⟩
    exact ⟨⟨j,⟨1,by simp [Event.ends]⟩⟩,rfl,rfl⟩
  | true =>
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show p ∈ (Y.events.get j).replacements from hs)
    exact ⟨⟨j,k.succ.succ⟩,rfl,decide_eq_true (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.zero_le k.val)))⟩

theorem Reserved.slot (bound : Reserved Y) (i : Y.Slot) {u : ℝ} (le : u ≤ Y.D.finish)
    (h : live Y.D u (slotPiece Y i)) :
    width Y.D u (slotPiece Y i).left (slotPiece Y i).right ≤ Y.span i :=
  bound _ (List.get_mem ..) _ (List.get_mem ..) u le h

/-- Padding separates the initial and final edges from internal ends
even after choosing the actual working interval. -/
theorem ledger_source (data : Ledger Y S) (start : Y.s ≤ -4) (stop : L + 5 ≤ Y.D.finish)
    {z : Life} (hz : z ∈ S) {R : Work} (left : R.first ≤ z.piece.born + 2)
    (right : z.stop - 3 ≤ R.last) {side : Bool} (inside : R.edge side ∈ Ioo (-2) (L + 2)) :
    edgeSource Y z.piece side := by
  cases side with
  | true =>
    change -2 < R.first ∧ _ at inside
    rcases data.birth z hz with init | ⟨_,ev,mem,h⟩
    · linarith only [inside.1,left,start,Y.start.2.2 _ init]
    exact ⟨ev,mem,h.2⟩
  | false =>
    change _ ∧ R.last < L + 2 at inside
    rcases data.death z hz with last | ⟨ev,mem,h⟩
    · linarith only [inside.2,right,stop,last]
    exact ⟨ev,mem,h.2⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
