module

public import SquarePacking.SquareCovering.Sharp.ModelProfile
public import SquarePacking.WastedSpace.SharpWaste.VerticalTest
import Mathlib.Tactic.Linarith

/-! # Detecting the two transverse frequencies in a cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*} [Countable ι] {tile : ι → UnitSquare} {frame : UnitSquare}
  {M e α W : ℝ}

theorem measurable_horizontal (tile : ι → UnitSquare) :
    Measurable (horizontalCharacter tile) :=
  (unit_measurable (fun i => (tile i).canonical.swapAxes)).comp measurable_swap

theorem measurable_vertical (tile : ι → UnitSquare) : Measurable (verticalCharacter tile) :=
  unit_measurable (UnitSquare.canonical ∘ tile)

theorem character_distance {F : Point → ℂ} (mf : Measurable F) (nf : ∀ p, ‖F p‖ = 1)
    (b : ℂ) (z : Point) (R : ℝ) : IntegrableOn (fun p => ‖F p - b‖) (box z R) := by
  apply (integrableOn_const (C := 1 + ‖b‖) (compact_box _ _).measure_ne_top).mono'
    (mf.sub measurable_const).norm.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by rw [nf])

def Detected (F : Point → ℂ) (M e α : ℝ) :=
  ∀ {B : ℝ → ℝ}, VariationBound F (3 * M / e) B →
    e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2 →
    ∃ a, DiagonalTest (3 * M) 1 a ∧ α * M / 4 ≤ ‖profileTest a (scaledPhase F e) (3 * M)‖

theorem detect_horizontal (hm : 10 ≤ M) (he : 0 < e) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (freq : α * e ≤ |Real.sin frame.angle|) (b : ℂ)
    (flat : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2) :
    Detected (rotatedPhase tile frame .horizontal) M e α := by
  have sub : 2 * (3 * M / e) ≤ 10 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hi := character_distance (measurable_horizontal tile) (fun _ => norm_axialPhase ..)
    b frame.center (10 * M / e)
  intro B v cost
  exact exists_offset_test (unit_rotated ..) (norm_rotatedPhase tile frame .horizontal)
    frame hm he ha ha' freq b ((mul_le_mul_of_nonneg_left
      (horizontal_offset_of_integrable frame b sub hi) (sq_nonneg e)).trans flat) v cost

theorem detect_vertical (hm : 10 ≤ M) (he : 0 < e) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (freq : α * e ≤ |Real.sin frame.angle|) (b : ℂ)
    (flat : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2) :
    Detected (rotatedPhase tile frame .vertical) M e α := by
  have sub : 2 * (3 * M / e) ≤ 10 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hi := character_distance (measurable_vertical tile) (fun _ => norm_axialPhase ..)
    b frame.center (10 * M / e)
  have band : α * e ≤ |Real.sin frame.swapAxes.angle| := by
    simpa only [UnitSquare.swapAxes, Real.sin_neg, abs_neg] using freq
  intro B v cost
  exact exists_offset_test (unit_rotated ..) (norm_rotatedPhase tile frame .vertical)
    frame.swapAxes hm he ha ha' band b ((mul_le_mul_of_nonneg_left
      (vertical_offset_of_integrable frame b sub hi) (sq_nonneg e)).trans flat) v cost

/-- The two flatness tests cannot both pass at a tilted, low-excess center. -/
theorem ModelEstimates.two_flat (h : ModelEstimates tile frame M e W)
    (hm : 10 ≤ M) (he : 0 < e) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (cost : variationCost M W ≤ α * M / 2) (freq : α * e ≤ |Real.sin frame.angle|) (a b : ℂ)
    (hor : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖horizontalCharacter tile p - a‖) ≤ α * M ^ 2)
    (ver : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2) :
    (α * M / 4) ^ 2 ≤ productCost M W := by
  have mp : 0 < M := by linarith
  obtain ⟨_, vx, ix⟩ := h.variation .horizontal
  obtain ⟨_, vy, iy⟩ := h.variation .vertical
  obtain ⟨g, hg, dx⟩ := detect_horizontal hm he ha ha' freq a hor vx (ix.trans cost)
  obtain ⟨f, hf, dy⟩ := detect_vertical hm he ha ha' freq b ver vy (iy.trans cost)
  rw [sq]
  exact (mul_le_mul dy dx (by positivity) (norm_nonneg _)).trans (h.product mp he f g hf hg)

end SquarePacking.SquareCovering.Sharp
