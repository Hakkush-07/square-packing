module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed endpoint comparison with an explicit boundary term
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

variable {A : Set Point} {g : Point → ℝ} {C : ℝ}

open Classical in
private theorem sign_account (nn : ∀ z, 0 ≤ g z) (a b : Point) (A : Set Point) :
    2 * A.indicator (fun z => ENNReal.ofReal (g z - g a)) b +
      A.indicator (fun z => ENNReal.ofReal (g z)) a ≤
    A.indicator (fun z => ENNReal.ofReal |g z - g a|) b +
      (if b ∈ A then 0 else A.indicator (fun z => ENNReal.ofReal (g z)) a) +
      A.indicator (fun z => ENNReal.ofReal (g z)) b := by
  by_cases hb : b ∈ A
  · simp only [indicator_of_mem hb,ite_eq_left hb,add_zero]
    apply (add_le_add le_rfl (indicator_le_self' (fun _ _ => zero_le) _)).trans
    rw [← ENNReal.ofReal_add (abs_nonneg _) (nn _)]
    by_cases ge : g a ≤ g b
    · rw [two_mul,← ENNReal.ofReal_add (sub_nonneg.mpr ge) (sub_nonneg.mpr ge),
        ← ENNReal.ofReal_add (by linarith) (nn a),abs_of_nonneg (sub_nonneg.mpr ge)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (lt_of_not_ge ge).le),mul_zero,zero_add,
      abs_of_neg (sub_neg.mpr (lt_of_not_ge ge))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  simp [hb]

open Classical in
/-- Twice the gain on a single target region costs the absolute
difference there plus an exit term and the minimum-Jacobian loss.
The same formula holds for either sign of travel. -/
theorem signed_target_finite (hv : ContDiff ℝ 1 v) (h : ℝ)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (ma : MeasurableSet A) (fa : (∫⁻ z in A, ENNReal.ofReal (g z)) ≠ ∞) :
    let X := arrival F 0 ⁻¹' A
    let Y := arrival F h ⁻¹' A
    let m := flightMeasure F h
    2 * (∫⁻ z in Y, ENNReal.ofReal (g (arrival F h z) - g (arrival F 0 z)) ∂m) ≤
      (∫⁻ z in Y, ENNReal.ofReal |g (arrival F h z) - g (arrival F 0 z)| ∂m) +
      (∫⁻ z in X \ Y, ENNReal.ofReal (g (arrival F 0 z)) ∂m) +
      ENNReal.ofReal C * ∫⁻ z, weightLoss F h 0 z := by
  intro X Y m
  let G := A.indicator (fun z => ENNReal.ofReal (g z))
  have mG : Measurable G := mg.ennreal_ofReal.indicator ma
  have bound : ∀ z, G z ≤ ENNReal.ofReal C := fun z =>
    indicator_le (fun x _ => ENNReal.ofReal_le_ofReal (cap x)) z
  let L := fun z => G (arrival F 0 z)
  let R := fun z => G (arrival F h z)
  have l : Measurable L := mG.comp (arrival_continuous F 0).measurable
  have r : Measurable R := mG.comp (arrival_continuous F h).measurable
  have fl : (∫⁻ z, L z ∂m) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (arrival_area F hv left_mem_uIcc mG)
    unfold G
    rw [lintegral_indicator ma]
    exact fa
  have mx : MeasurableSet X := ma.preimage (arrival_continuous F 0).measurable
  have my : MeasurableSet Y := ma.preimage (arrival_continuous F h).measurable
  have mx' := mx.diff my
  have ex : Measurable ((X \ Y).indicator fun z => ENNReal.ofReal (g (arrival F 0 z))) :=
    (mg.comp (arrival_continuous F 0).measurable).ennreal_ofReal.indicator mx'
  have flux := flight_imbalance F hv h mG bound
  apply ENNReal.le_of_add_le_add_right fl
  rw [add_assoc _ (ENNReal.ofReal C * _),add_comm (ENNReal.ofReal C * _) _]
  apply le_trans _ (add_le_add le_rfl flux)
  simp only [← lintegral_indicator my,← lintegral_indicator mx']
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    ← lintegral_add_right _ l,← lintegral_add_right _ ex]
  change _ ≤ _ + (∫⁻ z, R z ∂m)
  rw [← lintegral_add_right _ r]
  apply lintegral_mono
  intro z
  have charge := sign_account nn (arrival F 0 z) (arrival F h z) A
  by_cases y : z ∈ Y
  · have b : arrival F h z ∈ A := y
    have out : z ∉ X \ Y := fun h => h.2 y
    simp only [indicator_of_mem y,indicator_of_notMem out,add_zero]
    simpa only [indicator_of_mem b,ite_eq_left b,add_zero,L,R,G] using charge
  by_cases x : z ∈ X
  · have ok : z ∈ X \ Y := ⟨x,y⟩
    have a : arrival F 0 z ∈ A := x
    simp only [indicator_of_notMem y,indicator_of_mem ok,mul_zero,zero_add,L,G,indicator_of_mem a]
    exact le_add_right le_rfl
  have a : arrival F 0 z ∉ A := x
  simp only [indicator_of_notMem y,mul_zero,L,G,indicator_of_notMem a,zero_add]
  exact zero_le

/-- Finite-area version for bounded targets. -/
theorem signed_target (hv : ContDiff ℝ 1 v) (h : ℝ)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (ma : MeasurableSet A) (fa : volume A ≠ ∞) :
    let X := arrival F 0 ⁻¹' A
    let Y := arrival F h ⁻¹' A
    let m := flightMeasure F h
    2 * (∫⁻ z in Y, ENNReal.ofReal (g (arrival F h z) - g (arrival F 0 z)) ∂m) ≤
      (∫⁻ z in Y, ENNReal.ofReal |g (arrival F h z) - g (arrival F 0 z)| ∂m) +
      (∫⁻ z in X \ Y, ENNReal.ofReal (g (arrival F 0 z)) ∂m) +
      ENNReal.ofReal C * ∫⁻ z, weightLoss F h 0 z := by
  apply signed_target_finite F hv h mg nn cap ma
  apply ne_top_of_le_ne_top _ (setLIntegral_mono' ma
    (g := fun _ => ENNReal.ofReal C) (fun z _ => ENNReal.ofReal_le_ofReal (cap z)))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fa

end SquarePacking.WastedSpace.SharpWaste.Gap
