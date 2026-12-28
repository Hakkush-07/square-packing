module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LongBand
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripProjection
import Mathlib.Tactic.Linarith

/-! # Restricting the long variation test to the remaining paths -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)

theorem sample_volume (hv : ContDiff ℝ 1 v) (y : ℝ)
    {W : Set ℝ} (mw : MeasurableSet W) :
    let Y := {z | F.label (z,y) ∈ W}
    MeasurableSet Y ∧ volume Y ≤ volume W + ∫⁻ u, lineFlux v u := by
  intro Y
  have cf : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label hv p).continuousAt
  have my : MeasurableSet Y :=
    mw.preimage (cf.comp (continuous_id'.prodMk continuous_const)).measurable
  refine ⟨my,?_⟩
  obtain ⟨mf,eq⟩ := label_flux F hv
  have mass := F.lintegral_section hv y (Y.indicator (fun _ => (1 : ℝ≥0∞)))
  rw [lintegral_indicator my,setLIntegral_const,one_mul] at mass
  have vol : volume W = ∫⁻ z, W.indicator (fun _ => (1 : ℝ≥0∞)) z := by
    rw [lintegral_indicator mw,setLIntegral_const,one_mul]
  rw [← mass,vol,← eq,← lintegral_add_right _ mf]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases mem : z ∈ W
  · rw [indicator_of_mem (show F.position y z ∈ Y by simpa [Y,F.label_position] using mem),
      indicator_of_mem mem,mul_one]
    apply le_trans _ (add_le_add le_rfl
      ((distortion_le F hv y z).trans (setLIntegral_le_lintegral ..)))
    unfold distortion
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (F.jacobian y z - 1)])
  rw [indicator_of_notMem (show F.position y z ∉ Y by
    simpa [Y,F.label_position] using mem),mul_zero]
  exact zero_le

/-- Throw out a set W of entering labels. Only its width and two global
flux terms are lost, regardless of the number of components. -/
theorem flight_lower_off (hv : ContDiff ℝ 1 v) {h y : ℝ} {A W : Set ℝ}
    (ma : MeasurableSet A) (mw : MeasurableSet W) {g : Point → ℝ≥0∞}
    (mg : Measurable g) {C : ℝ≥0∞} (bound : ∀ x ∈ A, C ≤ ∫⁻ t, g (t, F.label (x, y))) :
    C * (volume A - (volume W + 2 * ∫⁻ t, lineFlux v t)) ≤
      ∫⁻ z, (Prod.snd ⁻¹' W)ᶜ.indicator g z ∂flightMeasure F h := by
  let Y := {z | F.label (z,y) ∈ W}
  obtain ⟨my,vol⟩ := sample_volume F hv y mw
  have le : volume A ≤ volume (A \ Y) + (volume W + ∫⁻ u, lineFlux v u) :=
    (measure_mono (show A ⊆ (A \ Y) ∪ Y from fun _ ha =>
      or_iff_not_imp_right.mpr fun hn => ⟨ha,hn⟩)).trans
      ((measure_union_le ..).trans (add_le_add le_rfl vol))
  apply le_trans _ (flight_lower F hv (y := y) (ma.diff my)
    (mg.indicator (mw.preimage measurable_snd).compl) (C := C) ?_)
  · apply mul_le_mul_right
    rw [two_mul,← add_assoc,← tsub_tsub]
    exact tsub_le_tsub_right (tsub_le_iff_right.mpr le) _
  intro z hz
  apply (bound z hz.1).trans
  apply lintegral_mono
  intro t
  exact (indicator_of_mem (show (t,F.label (z,y)) ∈ (Prod.snd ⁻¹' W)ᶜ from hz.2) _).ge

end SquarePacking.WastedSpace.SharpWaste.Gap
