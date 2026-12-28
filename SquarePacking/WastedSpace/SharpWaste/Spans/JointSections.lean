module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Apply the section bound in each direction of the combined family
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

namespace Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem sections (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pw : 0 < W) (pe : 0 < e) (nk : 0 ≤ k) (pad : 1 ≤ 3 * U) (nz : 0 ≤ Z)
    (pg : 0 < γ) (sg : γ ≤ 1 / 10) (start : s ≤ -4) (stop : L + 5 ≤ r)
    {R : Index f → Work} (near : ∀ i, Adjusted (windows f i) (R i))
    {η κ : ℝ} (ready : ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (d : TransportDirection) :
    SectionBound (shortSet (windows f) (long f) d) (windows f) R
      ((Z + 2 * (3 * U)) * (2 * k * e)) := by
  have sel := selection f pw.le pg sg start stop near
  have p := short_pieces (parallel f) ready (P.pinwheelCompletion_disjoint hl hl) hp hs nk pe sel d
  obtain ⟨j,rfl⟩ : ∃ j, axis j = d := by
    cases d
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  refine covered_section hl hp hs nk pe pad nz sel p ?_ (by linarith : s ≤ -2)
    (by linarith : L + 2 ≤ r) (f j).cover (fun i => ⟨⟨j,.inl i⟩,rfl,rfl⟩) ?_
  · rintro ⟨l,i | i⟩ hi
    · have := (mem_short.mp hi).2
      contradiction
    rw [← neg_mul]
    exact (f l).pad i
  intro i
  have t := (f j).retained.tube i
  refine ⟨t.axis,?_,t.start,t.stop⟩
  rw [t.left,t.right,← sub_pos,cell_width]
  exact pw

end Joint

end SquarePacking.WastedSpace.SharpWaste.Spans
