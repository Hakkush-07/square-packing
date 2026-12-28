module

public import SquarePacking.WastedSpace.SharpWaste.AngleBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reference angle and the error on covered points

Extend the signed coordinate from the central arc by a Lipschitz function
on the orientation circle. Average the resulting smooth field over a
moving square. Both operations are independent of the choice of center tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

/-- Translate the square to a fixed domain of integration. -/
theorem integral_box_translate (z : Point) (r : ℝ) (f : Point → ℝ) :
    (∫ p in box z r, f p) = ∫ p in box 0 r, f (z + p) := by
  have h : (fun p => z + p) ⁻¹' box z r = box 0 r := by
    ext p
    simp [mem_box_iff]
  rw [Measure.volume_eq_prod]
  have eq := (measurePreserving_add_left (volume.prod volume) z).setIntegral_preimage_emb
    (Homeomorph.addLeft z).measurableEmbedding f (box z r)
  rw [h] at eq
  exact eq.symm

theorem continuous_boxMean {f : Point → ℝ} (hf : Continuous f) (r : ℝ) :
    Continuous fun z => boxMean z r f := by
  simp only [boxMean, integral_box_translate _ _ f]
  apply Continuous.div_const
  exact continuous_parametric_integral_of_continuous
    (f := fun z p => f (z + p)) (hf.comp (continuous_fst.add continuous_snd)) (compact_box 0 r)

/-- A smooth signed field using the fixed probability kernel of radius three. -/
def referenceField (tile : ι → UnitSquare) : Point → ℝ :=
  angleAverage tile (-(Real.pi / 8)) (Real.pi / 8)

theorem reference_offset_mem : Real.pi / 8 ∈ Icc 0 (Real.pi / 4) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem smooth_referenceField
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    ContDiff ℝ 1 (referenceField tile) :=
  smooth_angleAverage hd _ reference_offset_mem

/-- The local reference β, the mean of the smooth signed field. -/
def referenceAngle (tile : ι → UnitSquare) (z : Point) (r : ℝ) : ℝ :=
  boxMean z r (referenceField tile)

theorem continuous_referenceAngle
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) (r : ℝ) :
    Continuous fun z => referenceAngle tile z r :=
  continuous_boxMean (smooth_referenceField hd).continuous r

/-- Absolute signed-angle error on the tile interiors, zero elsewhere.
Gaps have zero cost even for a nonzero reference angle. -/
def angleError (tile : ι → UnitSquare) (β : ℝ) : Point → ℝ :=
  tileField tile (fun i => |(tile i).signedAngle - β|)

theorem angleError_of_mem
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (β : ℝ) {i : ι} {p : Point} (hp : p ∈ (tile i).openTile) :
    angleError tile β p = |(tile i).signedAngle - β| :=
  tileField_of_mem tile hd _ hp

theorem angleError_nonneg
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (β : ℝ) (p : Point) : 0 ≤ angleError tile β p := by
  by_cases h : ∃ i, p ∈ (tile i).openTile
  · obtain ⟨i, hi⟩ := h
    rw [angleError_of_mem hd β hi]
    exact abs_nonneg _
  · exact le_of_eq (tileField_of_outside tile _ (not_exists.mp h)).symm

theorem integrableOn_angleError
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (β : ℝ) (z : Point) (r : ℝ) :
    IntegrableOn (angleError tile β) (box z r) ∧
    IntegrableOn (fun p => (angleError tile β p) ^ 2) (box z r) := by
  let B := Real.pi / 4 + |β|
  have hb (i : ι) : abs |(tile i).signedAngle - β| ≤ B := by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((tile i).abs_signedAngle.trans_le
      (tile i).inclination_le) le_rfl)
  have hp : 0 ≤ B := by unfold B; positivity
  refine ⟨(locallyIntegrable_tileField tile hd _ hp hb).integrableOn_isCompact (compact_box z r),
    (integrableOn_const (C := B ^ 2) (compact_box z r).measure_ne_top).mono'
      ((measurable_tileField tile hd _).pow_const 2).aestronglyMeasurable ?_⟩
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_tileField_le tile hd _ hp hb p) 2

end SquarePacking.WastedSpace.SharpWaste
