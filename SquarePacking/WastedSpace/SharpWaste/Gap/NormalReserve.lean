module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TestGaps
public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteBoxes
import Mathlib.Tactic.Linarith

/-! # A single directional reserve on the matched windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q σ S η : ℝ}

def testMargin (x : ℝ) (j : Bool) (Y : Set Point) :=
  marginRegion x (Metric.cthickening 2 ((axis j).physical '' Y))

private theorem empty_reserve {ι : Type} {tile : ι → UnitSquare} {Q : Tube tile δ}
    {V : Work} {u v B H : ℝ} (ready : Q.Ready V u v γ B H) (ν : Measure ℝ) :
    reserve Q V ν ∅ = 0 := by
  have eq : covered Q V ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    have room := ready.room t (extends_time ready ht.1)
    unfold Tube.width at room
    apply ht.2 (Q.F.position t Q.a + 1)
    change Q.F.position t Q.a < _ ∧ _ < Q.F.position t Q.b
    constructor <;> linarith only [room,ready.wide]
  simp [reserve,eq]

/-- The sum over the two axes collapses to a single sum. In particular
a long narrow band incurs no cost for its longitudinal projection. -/
theorem RunBudget.normal_sum (budget : RunBudget f R p q S σ η)
    (ω : Index f → Measure ℝ) (j : Bool) (Y : Set Point) :
    (∑ i, reserve (windows f i) (R i) (ω i)
      (marginRegion x (testRegion (axis j) Y (windows f i).d))) =
    ∑ i : (f j).Index, reserve ((f j).tube i) (R ⟨j,i⟩) (ω ⟨j,i⟩) (testMargin x j Y) := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [windows,(f j).axis,testMargin,testRegion,Set.sep_true]
  · intro l _ ne
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨_,_,ready⟩ := budget.2.2.2.1.1
    obtain ⟨_,_,good⟩ := ready ⟨l,i⟩
    have hne : axis l ≠ axis j := fun eq => ne (axis_injective eq)
    have empty : testRegion (axis j) Y (windows f ⟨l,i⟩).d = ∅ := by
      simp [windows,(f l).axis,testRegion,hne]
    rw [empty,marginRegion,Metric.cthickening_empty]
    exact empty_reserve good _
  exact fun h => False.elim (h (Finset.mem_univ j))

end SquarePacking.WastedSpace.SharpWaste.Gap
