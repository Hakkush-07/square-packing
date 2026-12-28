module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CellReserve
import Mathlib.Tactic.Linarith

/-! # All the variation lost by the matched family
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}
    {p q σ S η : ℝ}

private theorem short_reserves (budget : RunBudget f R p q S σ η)
    (ν : Index f → Measure ℝ) (j : Bool) {U : Set Point} (hu : IsClosed U) :
    (∑ i : ↥(f j).chosen,
      reserve ((f j).short i) (R ⟨j,.inr i⟩) (ν ⟨j,.inr i⟩) U) ≤
      movingMeasure (windows f) R (long f) ν (axis j) U := by
  have eq : (∑ i : ↥(f j).chosen, ((f j).short i).physicalMass
      (R ⟨j,.inr i⟩) (ν ⟨j,.inr i⟩) U) =
      movingMeasure (windows f) R (long f) ν (axis j) U := by
    rw [← short_mass]
    apply Finset.sum_bij (fun i _ => (⟨j,.inr i⟩ : Index f))
    · exact fun i _ => short_index f j i
    · intro i _ k _ e
      simpa using e
    · intro i hi
      obtain ⟨k,rfl⟩ := of_short_index f hi
      exact ⟨k,Finset.mem_univ k,rfl⟩
    · exact fun _ _ => rfl
  apply le_trans _ eq.le
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨_,_,ready⟩ := budget.2.2.2.1.1
  obtain ⟨_,_,data⟩ := ready ⟨j,.inr i⟩
  exact reserve_physical data hu

/-- Use the time measures of the restarted profile on the short windows.
On the long grid restore the low part, without changing the high measure.
The resulting family works simultaneously for every closed observation
region, in particular after the covered cells have been identified. -/
theorem RunBudget.common_reserve (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (sep : 2 * (q * (1 / x ^ 6)) < p) :
    ∃ ω : Index f → Measure ℝ,
      (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ω i)) ∧
      ∀ j, ∃ ν₁ ν₂, FieldPair f R j p q S η ν₁ ν₂ ∧
        ∀ U : Set Point, IsClosed U →
          (∑ i : (f j).Index, reserve ((f j).tube i) (R ⟨j,i⟩) (ω ⟨j,i⟩) U) ≤
            ν₁ U + (∑ i ∈ marked f R j U, lowBill f R j i) + ν₂ U := by
  classical
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨ν,short,grids⟩ := budget.measured_fields hl hp cap px sep
  choose μ law pair using grids
  choose θ time each using fun j i =>
    budget.cell_reserve hl hp hs (j := j) i (μ j i) (law j i)
  let ω : Index f → Measure ℝ := fun ⟨j,i⟩ =>
    Sum.elim (θ j) (fun k => ν ⟨j,.inr k⟩) i
  refine ⟨ω,?_,?_⟩
  · rintro ⟨j,i|i⟩
    · exact time j i
    exact short ⟨j,.inr i⟩
  intro j
  refine ⟨_,_,pair j,fun U hu => ?_⟩
  rw [Fintype.sum_sum_type]
  apply add_le_add _ (short_reserves budget ν j hu)
  rw [← short_mass,grid_indices,marked,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply each j i U hu
  intro mem
  rw [ite_eq_left (marked_iff.mp mem)]

end SquarePacking.WastedSpace.SharpWaste.Gap
