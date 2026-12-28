module

public import SquarePacking.WastedSpace.SharpWaste.RestartPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Material labels during a restart

Closed intervals cover the section. Their interiors distinguish the two
stopped pieces from one another and from every unchanged neighbor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Restart

variable {a b x : ℝ} {ps xs ys : List Restart.Piece} {p q : Restart.Piece}

def inside (p : Restart.Piece) (x : ℝ) := x ∈ Ioo p.left p.right

theorem label_bounds (cover : chain a ps b) (pos : ∀ p ∈ ps, p.left < p.right) :
    a ≤ b ∧ ∀ p ∈ ps, a ≤ p.left ∧ p.right ≤ b := by
  induction ps generalizing a with
  | nil => exact ⟨le_of_eq cover,by simp⟩
  | cons p ps ih =>
    obtain ⟨rfl,tail⟩ := (show a = p.left ∧ chain p.right ps b from cover)
    obtain ⟨lt,rest⟩ := List.forall_mem_cons.mp pos
    obtain ⟨le,h⟩ := ih tail rest
    refine ⟨lt.le.trans le,List.forall_mem_cons.mpr ⟨⟨le_rfl,le⟩,?_⟩⟩
    exact fun w hw => ⟨lt.le.trans (h w hw).1,(h w hw).2⟩

theorem label_cover (cover : chain a ps b) (pos : ∀ p ∈ ps, p.left < p.right)
    (wide : a < b) (hx : x ∈ Icc a b) : ∃ p ∈ ps, x ∈ Icc p.left p.right := by
  induction ps generalizing a with
  | nil => exact (wide.ne cover).elim
  | cons p ps ih =>
    obtain ⟨rfl,tail⟩ := (show a = p.left ∧ chain p.right ps b from cover)
    rcases le_or_gt x p.right with le | gt
    · exact ⟨p,by simp,hx.1,le⟩
    obtain ⟨q,mem,here⟩ := ih tail (List.forall_mem_cons.mp pos).2 (gt.trans_le hx.2) ⟨gt.le,hx.2⟩
    exact ⟨q,List.mem_cons_of_mem _ mem,here⟩

theorem label_unique (cover : chain a ps b) (pos : ∀ p ∈ ps, p.left < p.right)
    (hp : p ∈ ps) (hq : q ∈ ps) (xp : inside p x) (xq : inside q x) : p = q := by
  induction ps generalizing a with
  | nil => simp at hp
  | cons w ps ih =>
    obtain ⟨rfl,tail⟩ := (show a = w.left ∧ chain w.right ps b from cover)
    have rest := (List.forall_mem_cons.mp pos).2
    have after := (label_bounds tail rest).2
    rcases List.mem_cons.mp hp with rfl | h
    · rcases List.mem_cons.mp hq with rfl | g
      · rfl
      exact (xp.2.not_ge ((after q g).1.trans xq.1.le)).elim
    rcases List.mem_cons.mp hq with rfl | g
    · exact (xq.2.not_ge ((after p h).1.trans xp.1.le)).elim
    exact ih tail rest h g

theorem outside_pair (cover : chain a (xs ++ p :: q :: ys) b)
    (pos : ∀ w ∈ xs ++ p :: q :: ys, w.left < w.right)
    {w : Restart.Piece} (mem : w ∈ xs ∨ w ∈ ys) (hit : inside w x) :
    ¬ x ∈ Ioo p.left q.right := by
  obtain ⟨c,l,g⟩ := (chain_append ..).mp cover
  simp only [chain] at g
  rintro ⟨u,v⟩
  rcases mem with left | right
  · have le := ((label_bounds l (fun y hy => pos y (List.mem_append_left _ hy))).2 w left).2
    exact hit.2.not_ge (le.trans (g.1.le.trans u.le))
  have le := ((label_bounds g.2.2 (fun y hy => pos y (by simp [hy]))).2 w right).1
  exact v.not_ge (le.trans hit.1.le)

end SquarePacking.WastedSpace.SharpWaste.Spans
