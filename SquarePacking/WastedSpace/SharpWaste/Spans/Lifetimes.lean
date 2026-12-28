module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifetime records for a finite restart schedule

An unchanged interval keeps its birth time. Different records can share a
boundary time, including when several events happen simultaneously.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Restart

structure Life where
  piece : Restart.Piece
  stop : ℝ

def Life.contains (z : Life) (x u : ℝ) :=
  inside z.piece x ∧ u ∈ Ioo z.piece.born z.stop

def Partitioned (S : Finset Life) :=
  ∀ z ∈ S, ∀ w ∈ S, ∀ x u, z.contains x u → w.contains x u → z = w

structure Lifetimes (D : System) (s a b : ℝ) (ps : List Restart.Piece)
    (es : List Event) (S : Finset Life) : Prop where
  active : ∀ z ∈ S, live D z.stop z.piece
  horizon : ∀ z ∈ S, z.stop ≤ D.finish
  birth : ∀ z ∈ S, z.piece ∈ ps ∨ s ≤ z.piece.born ∧ ∃ ev ∈ es,
    ev.time = z.piece.born ∧ z.piece ∈ ev.replacements
  death : ∀ z ∈ S, z.stop = D.finish ∨
    ∃ ev ∈ es, ev.time = z.stop ∧ (z.piece = ev.first ∨ z.piece = ev.second)
  initial : ∀ p ∈ ps, ∃ z ∈ S, z.piece = p ∧ s ≤ z.stop
  cover : ∀ x ∈ Icc a b, ∀ u ∈ Icc s D.finish, ∃ z ∈ S,
    x ∈ Icc z.piece.left z.piece.right ∧ u ∈ Icc z.piece.born z.stop
  separate : Partitioned S

variable {D : System} {s t a b : ℝ} {xs ys ns ps : List Restart.Piece}
    {es : List Event} {S : Finset Life} {p q : Restart.Piece}

theorem extend_partition [DecidableEq Life]
    (cover : chain a (xs ++ p :: q :: ys) b)
    (pos : ∀ w ∈ xs ++ p :: q :: ys, w.left < w.right)
    (born : ∀ w ∈ ns, w.born = t)
    (tail : Lifetimes D t a b (xs ++ ns ++ ys) es S) :
    Partitioned (insert ⟨p,t⟩ (insert ⟨q,t⟩ S)) := by
  have away (w) (mem : w ∈ S) (x u : ℝ) (hit : w.contains x u) (lt : u < t) :
      ¬ x ∈ Ioo p.left q.right := by
    have past := hit.2.1.trans lt
    have m := (tail.birth w mem).resolve_right (fun h => past.not_ge h.1)
    simp only [List.mem_append] at m
    have other : w.piece ∈ xs ∨ w.piece ∈ ys := by
      rcases m with (h | h) | h
      · exact .inl h
      · exact (past.ne (born _ h)).elim
      exact .inr h
    exact outside_pair cover pos other hit.1
  have eq := pair_adjacent cover
  intro z hz w hw x u l r
  have left (h : inside p x) : x ∈ Ioo p.left q.right :=
    ⟨h.1,h.2.trans (eq.trans_lt (pos q (by simp)))⟩
  have right (h : inside q x) : x ∈ Ioo p.left q.right :=
    ⟨(pos p (by simp)).trans (eq.trans_lt h.1),h.2⟩
  simp only [Finset.mem_insert] at hz hw
  rcases hz with rfl | rfl | hz <;> rcases hw with rfl | rfl | hw
  · rfl
  · exact (l.1.2.not_ge (eq.le.trans r.1.1.le)).elim
  · exact (away _ hw _ _ r l.2.2 (left l.1)).elim
  · exact (r.1.2.not_ge (eq.le.trans l.1.1.le)).elim
  · rfl
  · exact (away _ hw _ _ r l.2.2 (right l.1)).elim
  · exact (away _ hz _ _ l r.2.2 (left r.1)).elim
  · exact (away _ hz _ _ l r.2.2 (right r.1)).elim
  exact tail.separate _ hz _ hw x u l r

theorem Lifetimes.piece_unique (data : Lifetimes D s a b ps es S)
    {z w : Life} (hz : z ∈ S) (hw : w ∈ S) (lz : z.piece.born < z.stop)
    (lw : w.piece.born < w.stop) (same : z.piece = w.piece) : z = w := by
  obtain ⟨x,left,right⟩ := exists_between (data.active _ hz).1
  rw [← same] at lw
  obtain ⟨u,lt,le⟩ := exists_between (lt_min lz lw)
  have a := lt_min_iff.mp le
  exact data.separate _ hz _ hw x u ⟨⟨left,right⟩,lt,a.1⟩
    (by unfold Life.contains; rw [← same]; exact ⟨⟨left,right⟩,lt,a.2⟩)

end SquarePacking.WastedSpace.SharpWaste.Spans
