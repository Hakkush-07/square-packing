module

public import SquarePacking.WastedSpace.SharpWaste.ReferenceAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating a family of translates

A displacement depending only on a finite auxiliary parameter preserves
the full-plane integral at every parameter. Apply this to all square
offsets for the waste and to all points on a segment for the gradient.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Integrate translates against any finite distribution of shifts. -/
theorem integral_translates {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : α → Point} (hd : Measurable d) {w : Point → ℝ}
    (hm : Measurable w) (hw : Integrable w) :
    Integrable (fun z => ∫ t, w (z + d t) ∂μ) ∧
    (∫ z, ∫ t, w (z + d t) ∂μ) = μ.real univ * ∫ p, w p := by
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F := fun q : Point × α => w (q.1 + d q.2)
  have mf : Measurable F := hm.comp (measurable_fst.add (hd.comp measurable_snd))
  have int : Integrable F (volume.prod μ) := by
    apply (integrable_prod_iff' mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t =>
      ((measurePreserving_add_right volume (d t)).integrable_comp hw.aestronglyMeasurable).mpr hw,
      ?_⟩
    have eq (t : α) : (∫ z, ‖F (z, t)‖) = ∫ z, ‖w z‖ :=
      integral_add_right_eq_self (fun z => ‖w z‖) (d t)
    simp_rw [eq]
    exact integrable_const _
  refine ⟨int.integral_prod_left, ?_⟩
  rw [← integral_prod F int, integral_prod_symm F int]
  simp only [F, integral_add_right_eq_self, integral_const, smul_eq_mul]

variable {ι : Type*} {tile : ι → UnitSquare}

theorem integral_wasteAt (tile : ι → UnitSquare)
    (fin : volume (⋃ i, (tile i).closedTile)ᶜ ≠ ⊤) :
    Integrable (wasteAt tile) ∧ (∫ p, wasteAt tile p) =
      (diskArea 10).toReal * (volume (⋃ i, (tile i).closedTile)ᶜ).toReal := by
  let U := (⋃ i, (tile i).closedTile)ᶜ
  have hm := (measurable_localWaste U 10).aemeasurable (μ := volume)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm (by
    rw [lintegral_localWaste]; exact ENNReal.mul_ne_top (diskArea_ne_top _) fin), ?_⟩
  rw [show (∫ p, wasteAt tile p) = _ from integral_toReal hm
    (ae_of_all _ fun p => (localWaste_ne_top U 10 p).lt_top),
    lintegral_localWaste, ENNReal.toReal_mul]

/-- Exact multiplicity of a local waste budget when the center ranges over the plane. -/
theorem integral_boxWaste (tile : ι → UnitSquare)
    (fin : volume (⋃ i, (tile i).closedTile)ᶜ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => boxWaste tile z r) ∧ (∫ z, boxWaste tile z r) =
      (2 * r) ^ 2 * ((diskArea 10).toReal * (volume (⋃ i, (tile i).closedTile)ᶜ).toReal) := by
  obtain ⟨hw, cost⟩ := integral_wasteAt tile fin
  let : IsFiniteMeasure (volume.restrict (box 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact_box 0 r).measure_lt_top⟩
  have h := integral_translates (volume.restrict (box 0 r)) measurable_id'
    (measurable_wasteAt tile) hw
  rw [measureReal_restrict_apply_univ, area_box 0 hr, cost] at h
  simp only [boxWaste, integral_box_translate _ _ (wasteAt tile)]
  exact h

end SquarePacking.WastedSpace.SharpWaste
