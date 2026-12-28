module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanSnapshot
import Mathlib.Tactic.Linarith

/-! # The two spans share one material variation budget -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {L cut τ C a b : ℝ} {A B : Snapshot L cut τ}

def leafFlips (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b y : ℝ) :=
  ∑ side : Bool, flipAt (A.labels F G a side) (B.labels F G b side) y

def exceptions (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b : ℝ) :=
  leafX F G a ⁻¹' A.bad ∪ leafX F G b ⁻¹' B.bad ∪
    crossingSet F G 0 a b ∪ crossingSet F G cut a b ∪ crossingSet F G L a b

theorem leaf_flips_le (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b y : ℝ) : leafFlips F G A B a b y ≤ 2 := by
  rw [leafFlips,Fintype.sum_bool,← one_add_one_eq_two]
  exact add_le_add (flip_le ..) (flip_le ..)

private theorem same_side {x y z : ℝ} (h : z ∉ uIcc x y) :
    (x < z ∧ y < z) ∨ (z < x ∧ z < y) := by
  rw [uIcc,mem_Icc,not_and_or,not_le,not_le] at h
  exact h.symm.imp max_lt_iff.mp lt_min_iff.mp

private theorem one_side {x y : ℝ} {f : ℝ → ℝ} (read : A.Reads C f)
    (m : x ∈ Icc 0 L) (ok : x ∉ A.bad) {side : Bool} (no : x ∉ A.run (!side))
    (eq : leafX F G a y = x) :
    f x = (A.labels F G a side).indicator (fun _ => C) y := by
  rw [read x m ok]
  have iff : x ∈ A.run false ∪ A.run true ↔ y ∈ A.labels F G a side := by
    rw [Snapshot.labels,mem_preimage,eq]
    cases side <;> simp_all
  by_cases hx : x ∈ A.run false ∪ A.run true
  · rw [indicator_of_mem hx,indicator_of_mem (iff.mp hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt iff.mpr hx)]

theorem leaf_change {f g : ℝ → ℝ} (ra : A.Reads C f) (rb : B.Reads C g)
    {y : ℝ} (good : y ∉ exceptions F G A B a b) :
    ENNReal.ofReal C * leafFlips F G A B a b y ≤
      ENNReal.ofReal |f (leafX F G a y) - g (leafX F G b y)| := by
  simp only [exceptions,mem_union,mem_preimage,not_or] at good
  obtain ⟨⟨⟨⟨ha,hb⟩,lo⟩,mid⟩,hi⟩ := good
  have left := same_side (show (0 : ℝ) ∉ uIcc (leafX F G a y) (leafX F G b y) from lo)
  have right := same_side (show L ∉ uIcc (leafX F G a y) (leafX F G b y) from hi)
  have center := same_side (show cut ∉ uIcc (leafX F G a y) (leafX F G b y) from mid)
  rw [leafFlips,Fintype.sum_bool]
  rcases center with lower|upper
  · have na : y ∉ A.labels F G a true := fun m => lower.1.not_ge (A.above m).1
    have nb : y ∉ B.labels F G b true := fun m => lower.2.not_ge (B.above m).1
    rw [flip_zero na nb,zero_add]
    rcases left with out | inside
    · rw [flip_zero (U := A.labels F G a false) (V := B.labels F G b false)
      (fun m => out.1.not_ge (A.below m).1)
        (fun m => out.2.not_ge (B.below m).1),mul_zero]
      exact zero_le
    have lim : cut ≤ L := (A.above (A.nonempty true).choose_spec).1.trans
      (A.above (A.nonempty true).choose_spec).2
    exact flip_change (one_side ra ⟨inside.1.le,lower.1.le.trans lim⟩ ha na rfl)
      (one_side rb ⟨inside.2.le,lower.2.le.trans lim⟩ hb nb rfl)
  have na : y ∉ A.labels F G a false := fun m => upper.1.not_ge (A.below m).2
  have nb : y ∉ B.labels F G b false := fun m => upper.2.not_ge (B.below m).2
  rw [flip_zero na nb,add_zero]
  rcases right with inside|out
  · have lim : 0 ≤ cut := (A.below (A.nonempty false).choose_spec).1.trans
      (A.below (A.nonempty false).choose_spec).2
    exact flip_change (one_side ra ⟨lim.trans upper.1.le,inside.1.le⟩ ha na rfl)
      (one_side rb ⟨lim.trans upper.2.le,inside.2.le⟩ hb nb rfl)
  rw [flip_zero (U := A.labels F G a true) (V := B.labels F G b true)
      (fun m => out.1.not_ge (A.above m).2)
    (fun m => out.2.not_ge (B.above m).2),mul_zero]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
