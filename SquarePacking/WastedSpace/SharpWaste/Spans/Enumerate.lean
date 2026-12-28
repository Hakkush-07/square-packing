module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Lifetimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recover all lifetimes by following the schedule backwards

At a step only the two stopped intervals are inserted. The next partition
already accounts for their replacements and the unchanged intervals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Restart

variable {D : System} {s t a b : ℝ} {xs ys ns ps : List Restart.Piece}
    {es : List Event} {S : Finset Life} {p q : Restart.Piece}

theorem end_lives (wide : a < b) (cover : chain a ps b)
    (now : ∀ p ∈ ps, live D s p) (le : s ≤ D.finish)
    (last : ∀ p ∈ ps, live D D.finish p) :
    ∃ S, Lifetimes D s a b ps [] S := by
  classical
  let S := ps.toFinset.image fun p => Life.mk p D.finish
  have mem (z : Life) : z ∈ S ↔ z.piece ∈ ps ∧ z.stop = D.finish := by
    cases z
    simp [S,eq_comm]
  have pos := fun p h => (now p h).1
  refine ⟨S,fun z h => ?_,fun z h => ((mem z).mp h).2.le,
    fun z h => .inl ((mem z).mp h).1,fun z h => .inl ((mem z).mp h).2,
    fun p hp => ⟨⟨p,D.finish⟩,(mem _).mpr ⟨hp,rfl⟩,rfl,le⟩,?_,?_⟩
  · rw [((mem z).mp h).2]
    exact last z.piece ((mem z).mp h).1
  · intro x hx u hu
    obtain ⟨v,hv,h⟩ := label_cover cover pos wide hx
    exact ⟨⟨v,D.finish⟩,(mem _).mpr ⟨hv,rfl⟩,h,(now v hv).2.1.trans hu.1,hu.2⟩
  intro z hz w hw x u l r
  obtain ⟨p,e⟩ := (mem z).mp hz
  obtain ⟨q,f⟩ := (mem w).mp hw
  have eq := label_unique cover pos p q l.1 r.1
  exact congrArg₂ Life.mk eq (e.trans f.symm)

theorem step_lives [DecidableEq Life] (wide : a < b)
    (cover : chain a (xs ++ p :: q :: ys) b)
    (now : ∀ w ∈ xs ++ p :: q :: ys, live D s w)
    (time : t ∈ Ico s D.finish)
    (ok : ∀ w ∈ xs ++ p :: q :: ys, live D t w)
    (made : fresh D t p.left q.right ns)
    (tail : Lifetimes D t a b (xs ++ ns ++ ys) es S) :
    Lifetimes D s a b (xs ++ p :: q :: ys) (⟨t,p,q,ns⟩ :: es)
      (insert ⟨p,t⟩ (insert ⟨q,t⟩ S)) := by
  have pos := fun w h => (now w h).1
  have first (w : Restart.Piece) (hw : w ∈ xs ++ p :: q :: ys) :
      ∃ z ∈ insert (Life.mk p t) (insert ⟨q,t⟩ S), z.piece = w ∧ t ≤ z.stop := by
    simp only [List.mem_append,List.mem_cons] at hw
    by_cases e : w = p
    · exact ⟨⟨p,t⟩,Finset.mem_insert_self ..,e.symm,le_rfl⟩
    by_cases f : w = q
    · exact ⟨⟨q,t⟩,by simp,f.symm,le_rfl⟩
    obtain ⟨z,hz,eq,le⟩ := tail.initial w (by simp only [List.mem_append]; tauto)
    exact ⟨z,by simp [hz],eq,le⟩
  refine ⟨?_,?_,?_,?_,?_,?_,extend_partition cover pos made.2.2 tail⟩
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact ok _ (by simp)
    · exact ok _ (by simp)
    exact tail.active _ hz
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact time.2.le
    · exact time.2.le
    exact tail.horizon _ hz
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact .inl (by simp)
    · exact .inl (by simp)
    rcases tail.birth _ hz with h | ⟨le,ev,m,u⟩
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inl (by simp [h])
      · exact .inr ⟨time.1.trans_eq (made.2.2 _ h).symm,_,List.mem_cons_self,(made.2.2 _ h).symm,h⟩
      exact .inl (by simp [h])
    exact .inr ⟨time.1.trans le,ev,List.mem_cons_of_mem _ m,u⟩
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact .inr ⟨_,List.mem_cons_self,rfl,.inl rfl⟩
    · exact .inr ⟨_,List.mem_cons_self,rfl,.inr rfl⟩
    rcases tail.death _ hz with eq | ⟨ev,m,u⟩
    · exact .inl eq
    exact .inr ⟨ev,List.mem_cons_of_mem _ m,u⟩
  · intro w hw
    obtain ⟨z,hz,e,h⟩ := first w hw
    exact ⟨z,hz,e,time.1.trans h⟩
  intro x hx u hu
  rcases le_total t u with after | before
  · obtain ⟨z,hz,atx,atu⟩ := tail.cover x hx u ⟨after,hu.2⟩
    exact ⟨z,by simp [hz],atx,atu⟩
  obtain ⟨w,hw,atx⟩ := label_cover cover pos wide hx
  obtain ⟨z,hz,eq,h⟩ := first w hw
  exact ⟨z,hz,eq.symm ▸ atx,by rw [eq]; exact (now w hw).2.1.trans hu.1,before.trans h⟩

theorem enumerate_lives (wide : a < b) (cover : chain a ps b)
    (now : ∀ p ∈ ps, live D s p) (run : Schedule D s ps es) :
    ∃ S, Lifetimes D s a b ps es S := by
  classical
  induction run with
  | done le last => exact end_lives wide cover now le last
  | step time ok _ _ made _ _ ih =>
    obtain ⟨S,tail⟩ := ih (replace_pair cover made.1) (by
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (h | h) | h
      · exact ok _ (by simp [h])
      · exact made.2.1 _ h
      exact ok _ (by simp [h]))
    exact ⟨_,step_lives wide cover now time ok made tail⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
