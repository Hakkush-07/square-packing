module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Tracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allocate actual event entries to the two internal ends

The charge uses the adjusted width. The proof only needs the lifetime
and the original two walls for each selected comparison window.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {α β : Type} [Fintype α] {n : ℕ} {L δ e N : ℝ}
    {P : Packing (Fin n) L L} {Q : α → Tube P.pinwheelCompletion δ}
    {R : α → Work} {long : α → Bool} {Y : β → Batch e N}
    {S : β → Finset Life} {d : β → TransportDirection}

def Adjusted {ι : Type} {tile : ι → UnitSquare} (T : Tube tile δ) (V : Work) :=
  V.first ∈ Icc (T.l + 2 - 1 / 4) (T.l + 2) ∧
  V.last ∈ Icc (T.r - 3) (T.r - 3 + 1 / 4)

structure Recorded (Y : Batch e N) (S : Finset Life) (d : TransportDirection)
    (T : Tube P.pinwheelCompletion δ) (p : Restart.Piece) : Prop where
  record : ∃ z ∈ S, z.piece = p ∧ z.piece.born < z.stop ∧ Tracks Y.D d T z

theorem allocate_one {B : Batch e N} {V : Finset Life} {dir : TransportDirection}
    {T : Tube P.pinwheelCompletion δ} {W : Work} {side : Bool}
    (data : Ledger B V) (reserve : Reserved B)
    (start : B.s ≤ -4) (stop : L + 5 ≤ B.D.finish)
    (near : Adjusted T W) (time : T.l + 5 ≤ T.r)
    (found : ∃ z ∈ V, Tracks B.D dir T z) (h : W.edge side ∈ Ioo (-2) (L + 2)) :
    ∃ slot : B.Slot, slotSide B slot = side ∧ Recorded B V dir T (slotPiece B slot) ∧
      T.width (W.edge side) ≤ B.span slot := by
  obtain ⟨z,hz,track⟩ := found
  rw [track.start,track.stop] at time
  unfold Adjusted at near
  rw [track.start,track.stop] at near
  obtain ⟨⟨l,ll⟩,⟨r,rr⟩⟩ := near
  obtain ⟨i,eq,f⟩ := source_slot (ledger_source data start stop hz ll r h)
  refine ⟨i,f,⟨z,hz,eq.symm,by linarith only [time],track⟩,?_⟩
  have ht : W.edge side ∈ Icc z.piece.born z.stop := by
    cases side <;> simp only [Work.edge,Bool.false_eq_true,↓reduceIte,mem_Icc] <;>
      constructor <;> linarith only [time,l,ll,r,rr]
  have alive := live_between (data.active z hz) ht
  have pay := reserve.slot i (ht.2.trans (data.horizon z hz)) (eq.symm ▸ alive)
  rw [eq] at pay
  rw [Tube.width,(track.walls _).1,(track.walls _).2]
  exact pay

theorem allocate_ends (data : ∀ j, Ledger (Y j) (S j)) (reserve : ∀ j, Reserved (Y j))
    (start : ∀ j, (Y j).s ≤ -4) (stop : ∀ j, L + 5 ≤ (Y j).D.finish)
    (dis : Parallel Q)
    (near : ∀ i, Adjusted (Q i) (R i)) (time : ∀ i, (Q i).l + 5 ≤ (Q i).r)
    (found : ∀ i, long i = false → ∃ j, ∃ z ∈ S j, Tracks (Y j).D (d j) (Q i) z) :
    AssignedEnds long Q R Y := by
  classical
  let A := ↥(internal long R L)
  have pick (a : A) : ∃ z : (j : β) × (Y j).Slot,
      slotSide (Y z.1) z.2 = a.val.2 ∧
      Recorded (Y z.1) (S z.1) (d z.1) (Q a.val.1) (slotPiece (Y z.1) z.2) ∧
      (Q a.val.1).width ((R a.val.1).edge a.val.2) ≤ (Y z.1).span z.2 := by
    obtain ⟨_,short,lo,hi⟩ := Finset.mem_filter.mp a.property
    obtain ⟨j,h⟩ := found a.val.1 short
    obtain ⟨i,hi⟩ := allocate_one (data j) (reserve j) (start j) (stop j)
      (near _) (time _) h (side := a.val.2) ⟨lo,hi⟩
    exact ⟨⟨j,i⟩,hi⟩
  choose slot good using pick
  suffices inj : Function.Injective slot from ⟨⟨slot,inj⟩,fun a => (good a).2.2⟩
  intro a b eq
  have u := good a
  rw [eq] at u
  have v := good b
  apply Subtype.ext
  refine Prod.ext ?_ (u.1.symm.trans v.1)
  obtain ⟨z,hz,x,lz,left⟩ := u.2.1.record
  obtain ⟨w,hw,y,lw,right⟩ := v.2.1.record
  exact track_unique (data _) dis hz hw lz lw left right (x.trans y.symm)

end SquarePacking.WastedSpace.SharpWaste.Spans
