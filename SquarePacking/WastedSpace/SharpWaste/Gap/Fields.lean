module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AreaScale
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long and restarted signals cannot overlap
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {z : Point} {p b μ : ℝ}

def live (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (z : Point) (i : ↥(f j).grid) :=
  let a : Index f := ⟨j,.inl i⟩
  z.2 ∈ Icc (R a).first (R a).last ∧ z.1 ∈ strip ((f j).large i) z.2

open Classical in
/-- A single physical field, extended by zero off the active long tubes.
Its arguments are in section coordinates, as for rowSignal. -/
def longReading (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ : ℝ) (z : Point) :=
  ∑ i : ↥(f j).grid, if live f R j z i then
    cut μ (((f j).large i).clipped (R ⟨j,.inl i⟩) z.2) else 0

private theorem in_tube (adj : ∀ i, Adjusted (windows f i) (R i)) {i : Index f}
    (ht : z.2 ∈ Icc (R i).first (R i).last) (hx : z.1 ∈ strip (windows f i) z.2) :
    z ∈ (windows f i).region := by
  exact ⟨by linarith [(adj i).1.1,ht.1],by linarith [(adj i).2.2,ht.2],hx⟩

theorem reading_eq (adj : ∀ i, Adjusted (windows f i) (R i)) {i : ↥(f j).grid}
    (hi : live f R j z i) :
    longReading f R j μ z = cut μ (((f j).large i).clipped (R ⟨j,.inl i⟩) z.2) := by
  classical
  rw [longReading,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi]
  intro u _ ne
  refine ite_eq_right fun hu => ne ?_
  have a := in_tube (i := ⟨j,.inl i⟩) (z := z) adj hi.1 hi.2
  have c := in_tube (i := ⟨j,.inl u⟩) (z := z) adj hu.1 hu.2
  exact (f j).retained.parallel u i (((f j).retained.tube u).axis.trans
    ((f j).retained.tube i).axis.symm) z c a

/-- In either direction, a live long tube forces the restarted reading
to vanish. This is pointwise and uses only the original disjointness. -/
theorem restarted_zero (adj : ∀ i, Adjusted (windows f i) (R i)) {i : ↥(f j).grid}
    (hi : live f R j z i) : rowSignal f R j z.2 z.1 = 0 := by
  by_contra nz
  obtain ⟨u,hu,ht,hx⟩ := active_strip (z := z) nz
  obtain ⟨m,rfl⟩ := of_short_index f hu
  exact disjoint_left.mp ((f j).apart m i) (in_tube adj ht hx)
    (in_tube (i := ⟨j,.inl i⟩) (z := z) adj hi.1 hi.2)

theorem long_zero (adj : ∀ i, Adjusted (windows f i) (R i))
    (nz : rowSignal f R j z.2 z.1 ≠ 0) : longReading f R j μ z = 0 := by
  classical
  apply Finset.sum_eq_zero
  exact fun _ _ => ite_eq_right fun hi => nz (restarted_zero adj hi)

end SquarePacking.WastedSpace.SharpWaste.Gap
