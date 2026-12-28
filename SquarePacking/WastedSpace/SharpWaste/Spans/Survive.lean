module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TrimArea
public import SquarePacking.WastedSpace.SharpWaste.Spans.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cover eligible points after the working ends have been adjusted

Outside one event set a point of the board has more than two time units
behind it and three ahead of it on its own lifetime. In particular the
same estimate accounts for every life too short to select.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {Y : Batch e N} {S : Finset Life}

theorem in_trims {ev : Event} (he : ev ∈ Y.events) {p : Restart.Piece} (hp : p ∈ ev.ends)
    {x : Point} (hit : x ∈ eventStrip Y.D ev.time p) : x ∈ trims Y := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact mem_iUnion.mpr ⟨⟨j,i⟩,hit⟩

theorem BoardSchedule.survive (data : BoardSchedule F r U Y S)
    (start : s ≤ -4) (stop : L + 5 ≤ r) {x : Point} (board : x ∈ Icc 0 L ×ˢ Icc 0 L)
    (out : x ∉ trims Y) :
    ∃ z ∈ S, touches F z x ∧ x.2 ∈ Ioo (z.piece.born + 2) (z.stop - 3) := by
  obtain ⟨z,hz,across,tm⟩ := data.cover x.1 board.1 x.2
    ⟨by linarith [board.2.1],by linarith [board.2.2]⟩
  have active := data.data.active _ hz
  have far (ev : Event) (he : ev ∈ Y.events) (hp : z.piece ∈ ev.ends) :
      x.2 ∉ Icc (ev.time - 3) (ev.time + 2) := by
    intro near
    apply out
    refine in_trims he hp ⟨near,?_,?_⟩
    · linarith only [(live_width (live_between active tm)).2,Y.D.up]
    rw [data.fit.walls]
    exact across
  refine ⟨z,hz,⟨tm,across⟩,?_,?_⟩
  · rcases data.data.birth _ hz with init | ⟨_,ev,he,atTime,mem⟩
    · linarith only [Y.start.2.2 _ init,data.start,start,board.2.1]
    apply lt_of_not_ge
    intro le
    apply far ev he (by simp [Event.ends,mem])
    rw [atTime]
    exact ⟨by linarith [tm.1],le⟩
  rcases data.data.death _ hz with last | ⟨ev,he,atTime,mem⟩
  · linarith only [last,data.stop,stop,board.2.2]
  apply lt_of_not_ge
  intro le
  apply far ev he (by simp only [Event.ends,List.mem_cons]; tauto)
  rw [atTime]
  exact ⟨le,by linarith [tm.2]⟩

theorem Anchored.cover {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {good : Point → Prop} {slope : Point → ℝ} (chosen : Anchored f good slope)
    (start : s ≤ -4) (stop : L + 5 ≤ r) (pn : 0 < N) (pe : 0 < e) :
    ∃ X : Set Point, MeasurableSet X ∧ volume X ≤
      ENNReal.ofReal (75 * ((diskArea 200).toReal * P.waste) / (N * e)) ∧
      ∀ R : ↥f.chosen → Work, (∀ i, Adjusted (f.short i) (R i)) →
      ∀ x ∈ Icc 0 L ×ˢ Icc 0 L, good x → x ∉ X →
        ∃ i, x.1 ∈ closedStrip (f.short i) x.2 ∧ x.2 ∈ Ioo (R i).first (R i).last := by
  obtain ⟨m,b⟩ := trim_area f.batch f.schedule.fit.wall_continuous pn pe
  refine ⟨trims f.batch,m,b.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left f.schedule.cost (by norm_num)) (by positivity))),?_⟩
  intro R near x board ok out
  obtain ⟨z,hz,hit,l,r⟩ := f.schedule.survive start stop board out
  have mem : z ∈ f.chosen := (chosen.chosen _).mpr ⟨hz,by linarith,_,ok,hit⟩
  let i : ↥f.chosen := ⟨z,mem⟩
  have track := f.track i
  refine ⟨i,?_,?_⟩
  · rw [closedStrip,(track.walls x.2).1,(track.walls x.2).2,f.schedule.fit.walls]
    exact hit.2
  have a := (near i).1.2
  have b := (near i).2.1
  rw [track.start] at a
  rw [track.stop] at b
  exact ⟨a.trans_lt l,r.trans_le b⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
