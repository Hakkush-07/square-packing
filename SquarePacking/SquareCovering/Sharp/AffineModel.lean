module

public import SquarePacking.SquareCovering.Sharp.Detection
public import SquarePacking.WastedSpace.SharpWaste.AffineTransfer
public import SquarePacking.WastedSpace.SharpWaste.ColumnModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local affine model with uniform horizontal traces and its exchanged form -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*} [Countable ι] {tile : ι → UnitSquare} {frame : UnitSquare}
  {M e α W : ℝ}

theorem model_error_measurable
    (frame : UnitSquare) (c : ℂ) : Measurable (affineError tile frame c) := by
  rw [show affineError tile frame c = _ from funext (affineError_eq tile frame c)]
  exact (((unit_rotated tile frame .vertical).comp
    frame.continuous_coord.measurable).sub measurable_const).norm

theorem model_error_integrable
    (frame : UnitSquare) (c : ℂ) (r : ℝ) :
    IntegrableOn (affineError tile frame c) (box frame.center r) := by
  apply (integrableOn_const (C := 1 + ‖c‖) (compact_box _ _).measure_ne_top).mono'
    (model_error_measurable (tile := tile) frame c).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [affineError_eq, Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])

theorem ModelEstimates.traces (h : ModelEstimates tile frame M e W)
    (hm : 0 < M) (he : 0 < e) (cos : 1 / 2 ≤ Real.cos frame.angle)
    (c : ℂ) {U : ℝ}
    (dist : profileDistance (scaledPhase (rotatedPhase tile frame .vertical) e) M c ≤ U) :
    let z := frame.center
    let D := variationCost M W + U
    (∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
      ∀ I ⊆ Icc (z.1 - M / e) (z.1 + M / e),
        e * (∫ x in I, affineError tile frame c (x, y)) ≤ 2 * D) ∧
    e ^ 2 * (∫ p in box z (M / e), affineError tile frame c p) ≤ 4 * M * D := by
  intro z D
  obtain ⟨B, var, cost⟩ := h.variation .vertical
  obtain ⟨g, ig, ng, area, pt⟩ := trace_majorant_of_measurable frame (unit_rotated ..) hm he var c
  have major : (∫ x in spanI (2 * M), g x) ≤ D := area.trans (add_le_add cost dist)
  have rows (y) (hy : y ∈ Icc (z.2 - M / e) (z.2 + M / e))
      (I : Set ℝ) (hI : I ⊆ Icc (z.1 - M / e) (z.1 + M / e)) :
      e * (∫ x in I, affineError tile frame c (x, y)) ≤ 2 * D :=
    (horizontal_trace_of_measurable frame cos hm he ig ng (model_error_measurable frame c)
      pt y hy I hI).trans (mul_le_mul_of_nonneg_left major (by norm_num))
  refine ⟨rows, ?_⟩
  apply (area_of_traces (z := z) (K := 2 * D) hm he (model_error_integrable frame c _)
    (fun y hy => rows y hy _ Subset.rfl)).trans_eq
  ring

theorem ModelEstimates.column (h : ModelEstimates tile frame M e W)
    (hm : 10 ≤ M) (he : 0 < e) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (cost : variationCost M W ≤ α * M / 2) (freq : α * e ≤ |Real.sin frame.angle|)
    (b : ℂ) (flat : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      e ^ 2 * (∫ p in box frame.center (M / e),
        ‖horizontalCharacter tile p - columnPhase frame c p‖) ≤ 6 * M * profileCost M α W := by
  obtain ⟨c, hc, _, area⟩ := h.constant_profile (by linarith) he ha cost
    .horizontal .vertical (by intro h; cases h) (detect_vertical hm he ha ha' freq b flat)
  have sub : 2 * (M / e) ≤ 3 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  exact ⟨c, hc, (mul_le_mul_of_nonneg_left
    (column_transfer_of_measurable frame c sub (unit_rotated ..)) (sq_nonneg e)).trans area⟩

variable {n : ℕ} {t : Fin n → UnitSquare} {L K : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem cos_modelFrame (t : Fin n → UnitSquare) (L : ℝ) (z : Point) (hm : 0 < M) (he : 0 < e) :
    1 / 2 ≤ Real.cos (modelFrame t L z M e).angle := by
  let r := 20 * M / e
  have hr : 0 < r := by unfold r; positivity
  have cmp := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (C := Real.pi / 8)
    (compact_box z r).measure_lt_top
    (f := reference t L) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact average_bound t L (abs_signedCap_le (by positivity)) p)
  rw [Real.norm_eq_abs, area_box z hr.le] at cmp
  have h : |(modelFrame t L z M e).angle| ≤ Real.pi / 8 := by
    change |boxMean z r (reference t L)| ≤ _
    rw [boxMean, abs_div, abs_of_pos (by positivity : 0 < (2 * r) ^ 2),
      div_le_iff₀ (by positivity)]
    exact cmp
  rw [← Real.cos_pi_div_three, ← Real.cos_abs (modelFrame t L z M e).angle]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  linarith [Real.pi_pos]

/-- A single unit multiplier works on the whole inner box and every horizontal subinterval. -/
theorem affine_model (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hm : 10 ≤ M) (he : 0 < e) (he' : e ≤ 1) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (hi : z ∈ (complete t L i).closedTile) (small : (complete t L i).inclination ≤ Real.pi / 16) :
    let frame := modelFrame t L z M e
    let W := boxError t L K z (100 * M / e)
    let D := variationCost M W + profileCost M α W
    W ≤ Real.pi / 96 → variationCost M W ≤ α * M / 2 → α * e ≤ |Real.sin frame.angle| →
    ∀ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e),
      ‖horizontalCharacter (complete t L) p - b‖) ≤ α * M ^ 2 →
    ∃ a : ℂ, ‖a‖ = 1 ∧
      (∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
        ∀ I ⊆ Icc (z.1 - M / e) (z.1 + M / e),
          e * (∫ x in I, affineError (complete t L) frame a (x, y)) ≤ 2 * D) ∧
      e ^ 2 * (∫ p in box z (M / e), affineError (complete t L) frame a p) ≤ 4 * M * D := by
  intro f W D low cost freq b flat
  have mp : 0 < M := by linarith
  have inp := local_inputs c hl opt hk h hm he he' low hi small
  obtain ⟨a, ha₁, dist, _⟩ := inp.constant_profile mp he ha cost .vertical .horizontal
    (by intro h; cases h) (detect_horizontal hm he ha ha' freq b flat)
  exact ⟨a, ha₁, inp.traces mp he (cos_modelFrame t L z mp he) a dist⟩

end SquarePacking.SquareCovering.Sharp
