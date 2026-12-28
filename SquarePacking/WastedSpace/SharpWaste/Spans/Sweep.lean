module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the signed steps

Each fixed time belongs to a set of starting times of length |h|.
This counts a point mass at a cut in exactly the same way as the
interior variation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ≥0∞}

def sweep (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (h t : ℝ) :=
  ∫⁻ u in uIcc t (t + h), f u ∂μ

private theorem window_measurable (mf : Measurable f) (h : ℝ) :
    Measurable (Function.uncurry (fun t => (uIcc t (t + h)).indicator f)) := by
  let I := {p : Point | p.2 ∈ uIcc p.1 (p.1 + h)}
  have m : MeasurableSet I := (measurableSet_le
    (measurable_fst.min (measurable_fst.add_const h)) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.max (measurable_fst.add_const h)))
  exact (mf.comp measurable_snd).indicator m

theorem sweep_measurable (mf : Measurable f) (h : ℝ) :
    Measurable (sweep μ f h) := by
  unfold sweep
  simpa only [lintegral_indicator measurableSet_uIcc] using
    (window_measurable mf h).lintegral_prod_right (ν := μ)

theorem sweep_integral (mf : Measurable f) (h : ℝ) :
    (∫⁻ t, sweep μ f h t) = ENNReal.ofReal |h| * ∫⁻ t, f t ∂μ := by
  have rev (t u : ℝ) :
      (uIcc t (t + h)).indicator f u = (uIcc (u - h) u).indicator (fun _ => f u) t := by
    have iff : u ∈ uIcc t (t + h) ↔ t ∈ uIcc (u - h) u := by
      rw [mem_uIcc,mem_uIcc]
      constructor <;> rintro (⟨a,b⟩ | ⟨a,b⟩)
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    by_cases m : u ∈ uIcc t (t + h)
    · rw [indicator_of_mem m,indicator_of_mem (iff.mp m)]
    rw [indicator_of_notMem m,indicator_of_notMem (mt iff.mpr m)]
  unfold sweep
  simp_rw [← lintegral_indicator measurableSet_uIcc]
  rw [lintegral_lintegral_swap (window_measurable mf h).aemeasurable,
    ← lintegral_const_mul _ mf]
  apply lintegral_congr
  intro u
  simp_rw [rev _ u]
  rw [lintegral_indicator measurableSet_uIcc,setLIntegral_const,Real.volume_interval,
    sub_sub_cancel,mul_comm]

/-- Cancel the translated signed mass before dividing by two. -/
theorem cancel_shift {P Z W E D : ℝ → ℝ≥0∞} (h : ℝ)
    (mz : Measurable Z) (fin : (∫⁻ t, Z t) ≠ ∞) (mw : Measurable W) (me : Measurable E)
    (step : ∀ t, P t + Z (t + h) ≤ Z t + W t + (E t + D (t + h))) :
    (∫⁻ t, P t) ≤ (∫⁻ t, W t) + ((∫⁻ t, E t) + ∫⁻ t, D t) := by
  have le := lintegral_mono (μ := volume) step
  have sh : Measurable (fun t => Z (t + h)) := mz.comp (measurable_id.add_const h)
  rw [lintegral_add_right _ sh,
    lintegral_add_left (f := fun x => Z x + W x) (mz.add mw),lintegral_add_left mz,
    lintegral_add_left me,
    lintegral_add_right_eq_self,lintegral_add_right_eq_self,add_comm _ (∫⁻ t, Z t),
    add_assoc (∫⁻ t, Z t)] at le
  exact ENNReal.le_of_add_le_add_left fin le

end SquarePacking.WastedSpace.SharpWaste.Spans
