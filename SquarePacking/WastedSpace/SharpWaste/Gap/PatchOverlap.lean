module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Panel
import Mathlib.Tactic.Linarith

/-! # Charging a bounded overlap collection to one uncovered region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {n : ℕ} {L γ R r : ℝ} {P : Packing (Fin n) L L}

def overlapAt (I : Finset ι) (Q : ι → PhasePatch) (z : Point) : ℝ :=
  ∑ i ∈ I, (Q i).outer.indicator (fun _ => (1 : ℝ)) z

/-- Apply the waste estimate on a single measurable region. The overlap
bound is needed only at uncovered points. -/
theorem patch_waste (I : Finset ι) (Q : ι → PhasePatch)
    (fits : ∀ i ∈ I, (Q i).Fits L γ R r) {V : Set Point}
    (mv : MeasurableSet V) (sub : ∀ i ∈ I, (Q i).outer ⊆ V)
    {K W : ℝ} (nk : 0 ≤ K) (nw : 0 ≤ W)
    (count : ∀ z ∈ V, z ∉ ⋃ j, (P.pinwheelCompletion j).closedTile → overlapAt I Q z ≤ K)
    (waste : volume (V ∩ (⋃ j, (P.pinwheelCompletion j).closedTile)ᶜ) ≤ ENNReal.ofReal W) :
    (∑ i ∈ I, volume.real ((Q i).holes P)) ≤ K * W := by
  let U := (⋃ j, (P.pinwheelCompletion j).closedTile)ᶜ
  have mu : MeasurableSet U :=
    (MeasurableSet.iUnion fun j => (P.pinwheelCompletion j).isClosed_closedTile.measurableSet).compl
  have mh (i) (hi : i ∈ I) : MeasurableSet ((Q i).holes P) :=
    (fits i hi).measurable.inter mu
  let g := fun i => ((Q i).holes P).indicator (fun _ => (1 : ℝ))
  have ig (i) (hi : i ∈ I) : Integrable (g i) :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      (fits i hi).finite)).integrable_indicator (mh i hi)
  have fin : volume (V ∩ U) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top waste
  have pay : Integrable ((V ∩ U).indicator (fun _ => K)) :=
    (integrableOn_const fin).integrable_indicator (mv.inter mu)
  have point (z : Point) : (∑ i ∈ I, g i z) ≤ (V ∩ U).indicator (fun _ => K) z := by
    by_cases hit : z ∈ V ∩ U
    · rw [indicator_of_mem hit]
      apply le_trans _ (count z hit.1 hit.2)
      apply Finset.sum_le_sum
      intro i _
      by_cases h : z ∈ (Q i).holes P
      · rw [show g i z = 1 from indicator_of_mem h _,indicator_of_mem h.1]
      rw [show g i z = 0 from indicator_of_notMem h _]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [indicator_of_notMem hit,Finset.sum_eq_zero]
    intro i hi
    exact indicator_of_notMem (show z ∉ (Q i).holes P from fun h => hit ⟨sub i hi h.1,h.2⟩) _
  have cost := integral_mono (integrable_finsetSum I ig) pay point
  rw [integral_finsetSum I ig,integral_indicator (mv.inter mu),setIntegral_const,
    smul_eq_mul] at cost
  have eq (i) (hi : i ∈ I) : (∫ z, g i z) = volume.real ((Q i).holes P) := by
    unfold g
    rw [integral_indicator (mh i hi),setIntegral_const,smul_eq_mul,mul_one]
  rw [Finset.sum_congr rfl eq,mul_comm] at cost
  exact cost.trans (mul_le_mul_of_nonneg_left (hole_bound nw waste) nk)

end SquarePacking.WastedSpace.SharpWaste.Gap
