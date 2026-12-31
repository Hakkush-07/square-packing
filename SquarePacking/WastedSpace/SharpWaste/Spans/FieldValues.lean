module

public import SquarePacking.WastedSpace.SharpWaste.Spans.StripError
public import SquarePacking.WastedSpace.SharpWaste.Spans.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short signals in the coordinates of one family

A nonzero value comes from exactly one live strip. This identifies
the local profile in the joint field in both directions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

section

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ velField reading} {R : Work}
    {ι' : Type} {S : Finset ι'} {T : ι' → Tube tile δ velField reading} {U : ι' → Work}
    {d : TransportDirection} {K : ℝ}

theorem Pieces.value_eq (data : Pieces S T U d K) {i : ι'} (hi : i ∈ S)
    {z : Point} (ht : z.2 ∈ Icc (U i).first (U i).last) (hx : z.1 ∈ strip (T i) z.2) :
    field S T U z.2 z.1 = (T i).value (U i) z.2 := by
  classical
  rw [field,Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx,trace,indicator_of_mem ht]
  intro j hj ne
  by_cases m : z.1 ∈ strip (T j) z.2
  · by_cases a : z.2 ∈ Icc (U j).first (U j).last
    · have ti := (data.data i hi).time ht
      have tj := (data.data j hj).time a
      exact (ne (data.parallel j i ((data.axis j hj).trans (data.axis i hi).symm) z
        ⟨tj.1,tj.2,m.1,m.2⟩ ⟨ti.1,ti.2,hx.1,hx.2⟩)).elim
    simp [trace,a]
  exact indicator_of_notMem m _

theorem active_strip {z : Point} (nz : field S T U z.2 z.1 ≠ 0) :
    ∃ i ∈ S, z.2 ∈ Icc (U i).first (U i).last ∧ z.1 ∈ strip (T i) z.2 := by
  by_contra h
  apply nz
  apply Finset.sum_eq_zero
  intro i hi
  by_cases m : z.1 ∈ strip (T i) z.2
  · have a : z.2 ∉ Icc (U i).first (U i).last := fun k => h ⟨i,hi,k,m⟩
    simp [trace,a]
  exact indicator_of_notMem m _

end

open Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem short_index (j : Bool) (i : ↥(f j).chosen) :
    (⟨j, .inr i⟩ : Index f) ∈ shortSet (windows f) (long f) (axis j) :=
  mem_short.mpr ⟨(f j).axis _,rfl⟩

theorem of_short_index {j : Bool} {i : Index f}
    (hi : i ∈ shortSet (windows f) (long f) (axis j)) :
    ∃ k : ↥(f j).chosen, i = ⟨j, .inr k⟩ := by
  obtain ⟨j',i⟩ := i
  have h := mem_short.mp hi
  obtain rfl := axis_injective (((f j').axis i).symm.trans h.1)
  cases i with
  | inl i => exact Bool.noConfusion h.2
  | inr i => exact ⟨i,rfl⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
