module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanRectangle

/-! # One measurable reference phase per column -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*}

def hitsColumn (Q : UnitSquare) (l u x : ℝ) :=
  ∃ y ∈ Icc l u, (x, y) ∈ Q.openTile

theorem hitsColumn_open (Q : UnitSquare) (l u : ℝ) :
    IsOpen {x | hitsColumn Q l u x} := by
  have eq : {x | hitsColumn Q l u x} =
      ⋃ y ∈ Icc l u, (fun x => (x,y)) ⁻¹' Q.openTile := by
    ext
    simp [hitsColumn]
  rw [eq]
  exact isOpen_biUnion fun _ _ => Q.isOpen_openTile.preimage
    (continuous_id'.prodMk continuous_const)

/-- Selection depends on the entire column interval and the family of
high tiles, never on the height pair used in the corner estimate. -/
theorem choose_column (q : ι → UnitSquare) (H : Finset ι) (l u : ℝ) :
    ∃ β : ℝ → ℂ, Measurable β ∧ (∀ x, ‖β x‖ = 1) ∧
      ∀ x, (∃ i ∈ H, hitsColumn (q i) l u x) →
        ∃ i ∈ H, hitsColumn (q i) l u x ∧ β x = yPhase (q i) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,measurable_const,fun _ => norm_one,by simp⟩
  | @insert i H _ ih =>
    obtain ⟨β,mβ,unit,get⟩ := ih
    let S := {x | hitsColumn (q i) l u x}
    refine ⟨S.piecewise (fun _ => yPhase (q i)) β,
      Measurable.piecewise (hitsColumn_open (q i) l u).measurableSet measurable_const mβ,?_,?_⟩
    · intro x
      by_cases inside : x ∈ S
      · rw [piecewise_eq_of_mem _ _ _ inside]
        exact norm_gridPhase _
      rw [piecewise_eq_of_notMem _ _ _ inside]
      exact unit x
    intro x hit
    by_cases inside : x ∈ S
    · exact ⟨i,Finset.mem_insert_self ..,inside,piecewise_eq_of_mem _ _ _ inside⟩
    rw [piecewise_eq_of_notMem _ _ _ inside]
    obtain ⟨k,hk,col⟩ := hit
    have ne : k ≠ i := by rintro rfl; exact inside col
    obtain ⟨j,hj,test⟩ := get x ⟨k,Finset.mem_of_mem_insert_of_ne hk ne,col⟩
    exact ⟨j,Finset.mem_insert_of_mem hj,test⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
