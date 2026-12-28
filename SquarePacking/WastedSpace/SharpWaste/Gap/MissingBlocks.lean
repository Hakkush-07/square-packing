module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SampleRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing isolated blocks into gaps on the selected mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Remove every isolated survivor, counting it against the missing
block on its left or the initial boundary. Any adjacent surviving pair
stays together. In particular the removal never needs to be iterated. -/
theorem repair_marks {n : ℕ} {X : Finset ℕ} (sub : X ⊆ Finset.range n) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.range n ∧ Z.card ≤ 2 * X.card + 1 ∧
      ∀ i < n, i ∉ Z →
        (0 < i ∧ i - 1 ∉ Z) ∨ (i + 1 < n ∧ i + 1 ∉ Z) := by
  let isolated := fun i : ℕ => (i = 0 ∨ i - 1 ∈ X) ∧ (n ≤ i + 1 ∨ i + 1 ∈ X)
  let S := (Finset.range n).filter isolated
  let Z := X ∪ S
  have bound : S ⊆ insert 0 (X.image (· + 1)) := by
    intro i hi
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hi
    rcases h.1 with rfl|left
    · exact Finset.mem_insert_self ..
    by_cases eq : i = 0
    · simp [eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i - 1,left,by omega⟩)
  have size : Z.card ≤ 2 * X.card + 1 := by
    have card := (Finset.card_le_card bound).trans (Finset.card_insert_le ..)
    have small : (X.image (· + 1)).card ≤ X.card := Finset.card_image_le
    exact (Finset.card_union_le X S).trans (by omega)
  refine ⟨Z,Finset.subset_union_left,Finset.union_subset sub (Finset.filter_subset ..),size,?_⟩
  intro i hi good
  have ok := not_or.mp (mt Finset.mem_union.mpr good)
  by_cases left : i = 0 ∨ i - 1 ∈ X
  · have next : ¬(n ≤ i + 1 ∨ i + 1 ∈ X) := fun h =>
      ok.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,left,h⟩)
    obtain ⟨lt,out⟩ := not_or.mp next
    refine .inr ⟨lt_of_not_ge lt,fun h => ?_⟩
    have iso := (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left out)).2
    simpa [ok.1] using iso.1
  obtain ⟨nz,out⟩ := not_or.mp left
  refine .inl ⟨by omega,fun h => ?_⟩
  have iso := (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left out)).2
  have eq : i - 1 + 1 = i := by omega
  simpa [eq,ok.1,hi.not_ge] using iso.2

/-- The same tests, including the width steps, are still available on
the repaired mesh. The separate exceptional set of short starts stays
unchanged. -/
theorem BlockSample.repair {n N k m : ℕ} {l u h ε t z : ℝ}
    {D : ℝ → ℝ} {ok : ℝ → Prop} {X Y : Finset ℕ}
    (test : BlockSample (Finset.range n) N k m l u h ε t D ok z X Y)
    (sub : X ⊆ Finset.range n) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.range n ∧ Z.card ≤ 2 * X.card + 1 ∧
      (∀ i < n, i ∉ Z → (0 < i ∧ i - 1 ∉ Z) ∨ (i + 1 < n ∧ i + 1 ∉ Z)) ∧
      BlockSample (Finset.range n) N k m l u h ε t D ok z Z Y := by
  obtain ⟨Z,inc,idx,size,pair⟩ := repair_marks sub
  exact ⟨Z,inc,idx,size,pair,fun i hi =>
    ⟨fun out => (test i hi).1 (fun h => out (inc h)),(test i hi).2⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
