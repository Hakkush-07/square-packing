module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Enumerate
public import SquarePacking.WastedSpace.SharpWaste.Spans.Live
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reserve enough width for adjusted endpoints

Use a largest live width up to the horizon. This single choice works for
both ends and does not require the adjustment times to be known.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {D : System} {s a b e N : ℝ} {ps : List Restart.Piece} {es : List Event}

theorem scheduled_active (run : Schedule D s ps es) :
    ∀ ev ∈ es, ev.time ≤ D.finish ∧ ∀ p ∈ ev.ends, live D ev.time p := by
  induction run with
  | done => simp
  | step time ok _ _ made _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨⟨time.2.le,?_⟩,ih⟩
    exact List.forall_mem_cons.mpr ⟨ok _ (by simp),
      List.forall_mem_cons.mpr ⟨ok _ (by simp),made.2.1⟩⟩

theorem widest_live (cont : ∀ x, Continuous fun t => D.wall t x)
    {p : Restart.Piece} (h : live D s p) (le : s ≤ D.finish) :
    ∃ t, live D t p ∧ ∀ u ≤ D.finish, live D u p →
      width D u p.left p.right ≤ width D t p.left p.right := by
  let V := Icc p.born D.finish ∩
    {u | D.cost p.left p.right p.born u ≤ D.B}
  have compact : IsCompact V := isCompact_Icc.inter_right
    (isClosed_le (D.cont h.1.le p.born) continuous_const)
  have mem : s ∈ V := ⟨⟨h.2.1,le⟩,h.2.2.2⟩
  obtain ⟨t,ht,maximal⟩ := compact.exists_isMaxOn ⟨s,mem⟩
    ((cont p.right).sub (cont p.left)).continuousOn
  exact ⟨t,⟨h.1,ht.1.1,h.2.2.1,ht.2⟩,fun u hu live' =>
    maximal (show u ∈ V from ⟨⟨live'.2.1,hu⟩,live'.2.2.2⟩)⟩

def Reserved (Y : Batch e N) :=
  ∀ ev ∈ Y.events, ∀ p ∈ ev.ends, ∀ u ≤ Y.D.finish, live Y.D u p →
    width Y.D u p.left p.right ≤ width Y.D (Y.time ev p) p.left p.right

theorem reserve_widths (cont : ∀ x, Continuous fun t => D.wall t x)
    (start : fresh D s a b ps) (order : s ≤ D.finish) (run : Schedule D s ps es)
    (trigger : D.B = N * (e * D.U)) :
    ∃ (time : Event → Restart.Piece → ℝ)
      (active : ∀ ev ∈ es, ∀ p ∈ ev.ends, live D (time ev p) p),
      Reserved (e := e) (N := N) ⟨D,s,a,b,ps,es,start,order,run,trigger,time,active⟩ := by
  classical
  have pick (ev : Event) (p : Restart.Piece) : ∃ t, ev ∈ es → p ∈ ev.ends →
      live D t p ∧ ∀ u ≤ D.finish, live D u p →
        width D u p.left p.right ≤ width D t p.left p.right := by
    by_cases h : ev ∈ es ∧ p ∈ ev.ends
    · obtain ⟨le,ok⟩ := scheduled_active run ev h.1
      obtain ⟨t,H⟩ := widest_live cont (ok p h.2) le
      exact ⟨t,fun _ _ => H⟩
    exact ⟨s,fun i j => (h ⟨i,j⟩).elim⟩
  choose time bound using pick
  exact ⟨time,fun ev i p j => (bound ev p i j).1,fun ev i p j => (bound ev p i j).2⟩

theorem Compatible.wall_continuous {n : ℕ} {L δ U : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    (fit : Compatible F D U N e) (x : ℝ) : Continuous fun t => D.wall t x := by
  rw [fit.walls]
  exact F.continuous_position.comp (continuous_id'.prodMk continuous_const)

end SquarePacking.WastedSpace.SharpWaste.Spans
