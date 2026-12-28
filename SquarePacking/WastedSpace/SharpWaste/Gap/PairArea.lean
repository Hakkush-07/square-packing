module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PathPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.TickPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Accumulating tests over paired labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Spans.Joint

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
    {s r δ y H B h ζ k c : ℝ} {cost : ℝ → ℝ} {v : Point → ℝ}
    {F : TransverseFlow v s} {g g' : Point → ℝ≥0∞} {X Y : Set ℝ}

/-- Test in transverse coordinates, keeping the original sample
measure on the longitudinal flow. The shift can have either sign. -/
theorem shifted_toll (budget : EntryBudget tile δ d F r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r)
    (nh : 0 ≤ H) (sh : H ≤ 1 / 2)
    (mx : MeasurableSet X) (safe : ∀ z ∈ X, Safe F cost y h H B z)
    (my : MeasurableSet Y) (sub : ∀ z ∈ Y, z + k ∈ X) (mg : Measurable g) :
    (∫⁻ z in Y, toll F (g ∘ Prod.swap) y r (z + k)) ≤
      ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, g z := by
  let T := toll F (g ∘ Prod.swap) y r
  have meas : Measurable (Function.uncurry fun z t => g (t,move F y t z)) :=
    mg.comp ((flight_measurable (F := F) (y := y) hv measurable_id).comp measurable_swap)
  calc
    _ ≤ ∫⁻ z in Y, X.indicator T (z + k) := by
      exact setLIntegral_mono' my fun z hz => (indicator_of_mem (sub z hz) T).symm.le
    _ ≤ ∫⁻ z, X.indicator T (z + k) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Icc s r, ∫⁻ z in X, g (t,move F y t z) := by
      rw [lintegral_add_right_eq_self (X.indicator T),lintegral_indicator mx]
      exact lintegral_lintegral_swap meas.aemeasurable
    _ ≤ _ := by
      rw [Measure.volume_eq_prod,lintegral_prod _ mg.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply le_trans _ (setLIntegral_le_lintegral (Icc s r) _)
      exact setLIntegral_mono' measurableSet_Icc fun t ht =>
        safe_marginal budget hv hy mx safe nh sh ht (fun a => g (t,a))

theorem pair_area (budget : EntryBudget tile δ d F r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r)
    (nh : 0 ≤ H) (sh : H ≤ 1 / 2)
    (mx : MeasurableSet X) (safe : ∀ z ∈ X, Safe F cost y h H B z)
    (my : MeasurableSet Y) (sub : Y ⊆ X) (shift : ∀ z ∈ Y, z + k ∈ X)
    (mg : Measurable g) (mg' : Measurable g')
    (test : ∀ z ∈ Y, ENNReal.ofReal c ≤ toll F (g ∘ Prod.swap) y r (z + k) +
      ENNReal.ofReal (4 * ζ) * toll F (g' ∘ Prod.swap) y r z) :
    ENNReal.ofReal c * volume Y ≤
      ENNReal.ofReal (1 + 4 * H) * ((∫⁻ z, g z) + ENNReal.ofReal (4 * ζ) * ∫⁻ z, g' z) := by
  have b := shifted_toll budget hv hy nh sh mx safe my shift mg
  have a := shifted_toll budget hv hy nh sh mx safe my (k := 0)
    (fun z hz => by simpa only [add_zero] using sub hz) mg'
  simp only [add_zero] at a
  have mt := toll_measurable F hv (mg'.comp measurable_swap) y r
  rw [← setLIntegral_const]
  apply (setLIntegral_mono' my test).trans
  rw [lintegral_add_right _ (show Measurable (fun z => ENNReal.ofReal (4 * ζ) *
      toll F (g' ∘ Prod.swap) y r z) from measurable_const.mul mt),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (add_le_add b (mul_le_mul_right a _)).trans_eq
  ring

/-- Trim the two endpoints and discard the bad labels together with
both translates, before choosing which sign the clock actually uses. -/
theorem paired_labels {l u E : ℝ} (ne : 0 ≤ E) (bad : volume X ≤ ENNReal.ofReal E) (nh : 0 ≤ h) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧
      ENNReal.ofReal (u - l - 2*h - 3*E) ≤ volume Y ∧
      ∀ z ∈ Y, ∀ a, |a - z| = h ∨ a = z → a ∈ Icc l u ∧ a ∉ X := by
  obtain ⟨U,mu,cu,out⟩ := remove_shifts ne bad h
  refine ⟨Icc (l+h) (u-h) \ U,measurableSet_Icc.diff mu,?_,?_⟩
  · rw [show u - l - 2*h = (u-h) - (l+h) by ring, ENNReal.ofReal_sub _ (by positivity),
      ← volume_Icc,tsub_le_iff_right]
    have incl : Icc (l+h) (u-h) ⊆ (Icc (l+h) (u-h) \ U) ∪ U :=
      fun _ ha => or_iff_not_imp_right.mpr fun out => ⟨ha,out⟩
    exact (measure_mono incl).trans ((measure_union_le ..).trans (add_le_add le_rfl cu))
  rintro z ⟨⟨lo,hi⟩,hz⟩ a ha
  refine ⟨?_,out z hz a ha⟩
  rcases ha with e|rfl
  · obtain ⟨e₁,e₂⟩ := abs_le.mp e.le
    constructor <;> linarith
  constructor <;> linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
