module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ColumnPhase
import Mathlib.Tactic.Ring

/-! # The area cost of replacing phases by a single value per column -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} (q : ι → UnitSquare) (l u : ℝ)

private theorem holes_measurable (S : Set ℝ) (ms : MeasurableSet S) :
    MeasurableSet (frameHoles q (S ×ˢ Icc l u)) :=
  (ms.prod measurableSet_Icc).diff
    (isOpen_iUnion fun i => (q i).isOpen_openTile).measurableSet

private theorem holes_section (x : ℝ) :
    Prod.mk x ⁻¹' frameHoles q (univ ×ˢ Icc l u) = edgeHoles q (Prod.mk x) l u := by
  ext z
  simp [frameHoles,edgeHoles]

private theorem column_measurable :
    Measurable (fun x => volume (edgeHoles q (Prod.mk x) l u)) := by
  simpa only [holes_section] using measurable_measure_prodMk_left (ν := volume)
    (holes_measurable q l u univ MeasurableSet.univ)

private theorem length_le (x : ℝ) :
    volume (edgeHoles q (Prod.mk x) l u) ≤ volume (Icc l u) := measure_mono sdiff_subset

theorem column_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (columnLoss q l u) μ := by
  apply Integrable.const_mul
  apply (integrable_const ((volume (Icc l u)).toReal)).mono'
    (column_measurable q l u).ennreal_toReal.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono measure_Icc_lt_top.ne (length_le q l u x)

/-- No selection of clean columns is needed in this integral. The
average vertical hole length costs precisely the uncovered area. -/
theorem column_area (a b : ℝ) :
    (∫ x in Icc a b, columnLoss q l u x) =
      2 * Real.pi * (volume (frameHoles q (Icc a b ×ˢ Icc l u))).toReal := by
  have cost : volume (frameHoles q (Icc a b ×ˢ Icc l u)) =
      ∫⁻ x in Icc a b, volume (edgeHoles q (Prod.mk x) l u) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (holes_measurable q l u _ measurableSet_Icc),
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      congr 1
      ext
      simp only [frameHoles,edgeHoles,mem_preimage,mem_prod,Set.mem_sdiff,hx,true_and,mem_iUnion]
    rw [indicator_of_notMem hx]
    rw [show Prod.mk x ⁻¹' frameHoles q (Icc a b ×ˢ Icc l u) = ∅ from
      eq_empty_of_forall_notMem (fun _ h => hx h.1.1),measure_empty]
  unfold columnLoss
  rw [integral_const_mul,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (column_measurable q l u).ennreal_toReal.aestronglyMeasurable,cost]
  simp only [ENNReal.ofReal_toReal ((length_le q l u _).trans_lt measure_Icc_lt_top).ne]

end SquarePacking.WastedSpace.SharpWaste.Gap
