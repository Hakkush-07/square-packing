module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightRegion
public import SquarePacking.WastedSpace.SharpWaste.Gap.CutSum

/-! # Return variation after a cut away from the region under test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Interval

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v : Point → ℝ} {s h C : ℝ} {F : TransverseFlow v s}
    {d : TransportDirection} {G : Point → ℝ} {ν : Measure Point}

/-- The field is kept on U. Only an endpoint in the boundary layer T
can contribute an extra jump. The test region Y is in physical
coordinates, while U and T are in the coordinates of the flow. -/
theorem Localizes.cut (loc : Localizes d F G ν C)
    (hv : ContDiff ℝ 1 v) (nn : ∀ z, 0 ≤ G (d.physical z)) (ph : 0 < h)
    {Y U T : Set Point} (my : MeasurableSet Y) (mt : MeasurableSet T)
    (cross : ∀ a b : Point, |a.2 - b.2| ≤ h → a ∈ U → b ∉ U → a ∈ T)
    (far : ∀ z : Point, d.physical z ∈ Y → ∀ a : Point, |a.2 - z.2| ≤ h → a ∉ U) :
    variationAt F (U.indicator (G ∘ d.physical)) h ≤
      ENNReal.ofReal h * ν Yᶜ + 2 * ∫⁻ z in T, ENNReal.ofReal (G (d.physical z)) := by
  let hit := {z | arrival F 0 z ∉ U ∧ arrival F h z ∉ U}
  have visit : Visits d F h Y hit := by
    intro z t ht hz
    rw [uIcc_of_le (by linarith : z.1 ≤ z.1 + h)] at ht
    constructor <;> apply far _ hz <;> simp only [arrival,abs_le] <;>
      constructor <;> linarith [ht.1,ht.2]
  have outside := (loc.2.2 h).1.1.2 Y hit my visit
  rw [abs_of_pos ph] at outside
  let fee := T.indicator (fun z => ENNReal.ofReal (G (d.physical z)))
  have mf : Measurable fee :=
    (loc.1.comp d.physical.continuous.measurable).ennreal_ofReal.indicator mt
  have endFee (k) (hk : k ∈ uIcc 0 h) :
      (∫⁻ z, fee (arrival F k z) ∂flightMeasure F h) ≤
        ∫⁻ z in T, ENNReal.ofReal (G (d.physical z)) := by
    exact (arrival_area F hv hk mf).trans_eq (lintegral_indicator mt _)
  rw [two_mul]
  apply le_trans _ (add_le_add outside
    (add_le_add (endFee 0 left_mem_uIcc) (endFee h right_mem_uIcc)))
  have meas (k) : Measurable (fun z => fee (arrival F k z)) :=
    mf.comp (arrival_continuous F k).measurable
  have both : Measurable (fun z => fee (arrival F 0 z) + fee (arrival F h z)) :=
    (meas 0).add (meas h)
  rw [← lintegral_add_left (meas 0),← lintegral_add_right _ both]
  apply lintegral_mono
  intro z
  dsimp only [absChange,Function.comp_apply]
  have close : |(arrival F h z).2 - (arrival F 0 z).2| ≤ h := by
    simp [arrival,abs_of_pos ph]
  by_cases a : arrival F 0 z ∈ U
  · rw [indicator_of_mem a]
    by_cases b : arrival F h z ∈ U
    · rw [indicator_of_mem b]
      apply le_add_right
      rw [indicator_of_mem (show z ∈ hitᶜ from fun hz => hz.1 a)]
      exact le_rfl
    rw [indicator_of_notMem b,zero_sub,abs_neg,Function.comp_apply,abs_of_nonneg (nn _)]
    apply le_add_left
    apply le_add_right
    unfold fee
    rw [indicator_of_mem (cross _ _ (by rwa [abs_sub_comm]) a b)]
  rw [indicator_of_notMem a]
  by_cases b : arrival F h z ∈ U
  · rw [indicator_of_mem b,sub_zero,Function.comp_apply,abs_of_nonneg (nn _)]
    apply le_add_left
    apply le_add_left
    unfold fee
    rw [indicator_of_mem (cross _ _ close b a)]
  rw [indicator_of_notMem b,sub_zero,abs_zero,ENNReal.ofReal_zero]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
