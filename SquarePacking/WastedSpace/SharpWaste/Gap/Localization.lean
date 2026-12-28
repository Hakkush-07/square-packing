module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Removal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing nearly saturated differences
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The path measure may carry the minimum Jacobian weight. The two
marginals then have the same upper bound, even for a reversed flight.
The estimate on the complement only concerns paths missing the test set. -/
theorem localized_variation (μ : Measure α) (m ν : Measure β) [IsFiniteMeasure ν]
    (s t : α → β) (ms : Measurable s) (mt : Measurable t)
    (ls : μ.map s ≤ m) (lt : μ.map t ≤ m)
    (Z : β → ℝ) (mz : Measurable Z) (b : ℝ) (A B : Set β)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (hit : Set α)
    (ends : ∀ z ∈ hit, s z ∈ B ∧ t z ∈ B)
    (l loss : ℝ≥0∞) (hl : l ≠ ⊤)
    (sat : l * ν univ ≤ (∫⁻ z, ENNReal.ofReal |Z (t z) - Z (s z)| ∂μ) + loss)
    (miss : (∫⁻ z, hitᶜ.indicator (fun x => ENNReal.ofReal |Z (t x) - Z (s x)|) z ∂μ) ≤
      l * ν Aᶜ) :
    l * ν A ≤ 2 * (∫⁻ y in B, ENNReal.ofReal |Z y - b| ∂m) + loss := by
  classical
  let e := B.indicator fun y => ENNReal.ofReal |Z y - b|
  let D := fun z => ENNReal.ofReal |Z (t z) - Z (s z)|
  have me : Measurable e := ((mz.sub (measurable_const (a := b))).norm.ennreal_ofReal).indicator mb
  have err (f : α → β) (mf : Measurable f) (h : μ.map f ≤ m) :
      (∫⁻ z, e (f z) ∂μ) ≤ ∫⁻ y in B, ENNReal.ofReal |Z y - b| ∂m := by
    rw [← lintegral_map me mf, ← lintegral_indicator mb]
    exact lintegral_mono' h le_rfl
  have bound : (∫⁻ z, D z ∂μ) ≤
      2 * (∫⁻ y in B, ENNReal.ofReal |Z y - b| ∂m) + l * ν Aᶜ := by
    calc
      _ ≤ ∫⁻ z, (e (t z) + e (s z)) + hitᶜ.indicator D z ∂μ := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ hit
        · obtain ⟨hs,ht⟩ := ends z hz
          apply le_add_right
          simp only [e, D, indicator_of_mem ht, indicator_of_mem hs,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by
            simpa [abs_sub_comm b (Z (s z))] using abs_sub_le (Z (t z)) b (Z (s z)))
        · simp only [indicator_of_mem (show z ∈ hitᶜ from hz)]
          exact le_add_left le_rfl
      _ ≤ _ := by
        rw [lintegral_add_left (show Measurable (fun z => e (t z) + e (s z)) from
            (me.comp mt).add (me.comp ms)),
          lintegral_add_left (show Measurable (fun z => e (t z)) from me.comp mt), two_mul]
        exact add_le_add (add_le_add (err t mt lt) (err s ms ls)) miss
  apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hl (measure_ne_top ν Aᶜ))
  rw [← mul_add, measure_add_measure_compl ma,add_right_comm _ loss]
  exact sat.trans (add_le_add bound le_rfl)

/-- Doubling the gain needs a signed bound on the *same* span. The
measure can include the minimum Jacobian, with either sign of travel. -/
theorem return_cost {μ : Measure α} (f : α → ℝ) (hf : Integrable f μ)
    (g ε : ℝ) (gain : g ≤ ∫ z, max (f z) 0 ∂μ) (flux : (∫ z, f z ∂μ) ≤ ε) :
    2 * g - ε ≤ ∫ z, |f z| ∂μ := by
  have eq : (∫ z, |f z| ∂μ) + (∫ z, f z ∂μ) = 2 * ∫ z, max (f z) 0 ∂μ := by
    rw [← integral_add hf.abs hf, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0 ≤ f z
    · simp [abs_of_nonneg h,max_eq_left h,two_mul]
    · simp [abs_of_neg (not_le.mp h),max_eq_right (not_le.mp h).le]
  linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
