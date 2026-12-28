module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Join both directions before adjusting any working ends

The index retains the direction and whether the tube came from a long
window or from a lifetime in the board schedule.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

namespace Joint

def axis (j : Bool) : TransportDirection := if j then .vertical else .horizontal

theorem axis_injective : Function.Injective axis := by
  intro i j e
  cases i <;> cases j <;> simp_all [axis]

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

abbrev Index := (j : Bool) × (f j).Index

def windows (i : Index f) := (f i.1).tube i.2

def long (i : Index f) := (f i.1).retainedIndex i.2

theorem parallel : Parallel (windows f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq p u v
  have a : axis i = axis j := ((f i).axis x).symm.trans (eq.trans ((f j).axis y))
  obtain rfl := axis_injective a
  exact congrArg (Sigma.mk i) ((f i).parallel x y eq p u v)

theorem selection (pw : 0 ≤ W) (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (start : s ≤ -4) (stop : L + 5 ≤ r)
    {R : Index f → Work} (near : ∀ i, Adjusted (windows f i) (R i)) :
    Selection (windows f) R (long f) L (1 - 5 * γ) γ W k e := by
  refine ⟨by linarith,pg.le,pw,?_,?_,?_⟩
  · rintro ⟨j,i | i⟩ mem
    · let z : Index f := ⟨j,.inl i⟩
      have t := (f j).retained.tube i
      have a : (R z).first ≤ ((f j).large i).l + 2 := (near z).1.2
      have b : ((f j).large i).r - 3 ≤ (R z).last := (near z).2.1
      rw [t.start] at a
      rw [t.stop] at b
      have w := t.mass
      rw [cell_width] at w
      exact ⟨t.slope,t.transform,by change (R z).first ≤ _; linarith,
        by change _ ≤ (R z).last; linarith,w⟩
    contradiction
  · rintro ⟨j,i | i⟩ mem
    · contradiction
    obtain ⟨_,_,t⟩ := (f j).launch i
    exact t.transform.trans (by rw [← t.slope]; rfl)
  rintro ⟨j,i | i⟩ mem
  · contradiction
  let z : Index f := ⟨j,.inr i⟩
  obtain ⟨_,_,t⟩ := (f j).launch i
  refine ⟨_,t.mass,?_⟩
  intro u hu
  have a : ((f j).short i).l + 2 - 1 / 4 ≤ u := (near z).1.1.trans hu.1
  have b : u ≤ ((f j).short i).r - 3 + 1 / 4 := hu.2.trans (near z).2.2
  rw [t.start] at a
  rw [t.stop] at b
  exact t.widths u ⟨by linarith,by linarith⟩

theorem ends (time : s + 5 ≤ r) (start : s ≤ -4) (stop : L + 5 ≤ r)
    {R : Index f → Work} (near : ∀ i, Adjusted (windows f i) (R i)) :
    AssignedEnds (long f) (windows f) R (fun j => (f j).batch) := by
  apply allocate_ends (S := fun j => (f j).lives) (d := axis)
    (fun j => (f j).schedule.data) (fun j => (f j).schedule.reserve)
    (fun j => (f j).schedule.start.trans_le start)
    (fun j => stop.trans_eq (f j).schedule.stop.symm)
    (parallel f) near (fun i => (f i.1).room time i.2)
  rintro ⟨j,i | i⟩ mem
  · contradiction
  exact ⟨j,i.val,(f j).sub i.property,(f j).track i⟩

theorem charge : (∑ j, (f j).batch.cost) ≤ 2 * (diskArea 200).toReal * P.waste := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat,mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => (f j).schedule.cost)

end Joint

end SquarePacking.WastedSpace.SharpWaste.Spans
