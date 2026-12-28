module

public import SquarePacking.WastedSpace.SharpWaste.SineError
public import SquarePacking.WastedSpace.SharpWaste.PhysicalPhase
public import SquarePacking.Fourier.DetectorConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The error of a vertical phase increment

Use a multiplicative comparison because the character has unit norm.
The sign of the shift is arbitrary.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

def shiftResidual (H : Point → ℂ) (h : ℝ) (v : Point → ℝ) (p : Point) : ℝ :=
  ‖H (p + (0, h)) - H p * gridPhase (-h * v p)‖

def sineResidual (tile : ι → UnitSquare) (δ h : ℝ) :=
  shiftResidual (horizontalCharacter tile) h (Real.sin ∘ signedField tile δ)

theorem measurable_sineResidual (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) {δ : ℝ} (hp : 0 < δ) (h : ℝ) :
    Measurable (sineResidual tile δ h) := by
  have mh : Measurable (horizontalCharacter tile) := measurable_character hd .horizontal
  have mg := Real.continuous_sin.comp (contDiff_signedField tile hd hp).continuous
  exact ((mh.comp (measurable_id'.add_const (0, h))).sub (mh.mul
    (continuous_gridPhase.measurable.comp (measurable_const.mul mg.measurable)))).norm

theorem integrableOn_sineResidual (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) {δ : ℝ} (hp : 0 < δ)
    (h : ℝ) (z : Point) (r : ℝ) : IntegrableOn (sineResidual tile δ h) (box z r) := by
  apply (integrableOn_const (C := (2 : ℝ)) (compact_box _ _).measure_ne_top).mono'
    (measurable_sineResidual hd hp h).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  unfold sineResidual shiftResidual
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (norm_sub_le ..).trans_eq
  rw [norm_mul, norm_gridPhase, mul_one]
  norm_num [horizontalCharacter]

theorem shiftResidual_change {H : Point → ℂ} (nh : ∀ p, ‖H p‖ = 1) (h : ℝ)
    (v w : Point → ℝ) (z : Point) :
    shiftResidual H h v z ≤ shiftResidual H h w z + 2 * Real.pi * |h| * |v z - w z| := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (H z * gridPhase (-h * w z)) _).trans
  apply add_le_add le_rfl
  rw [← mul_sub, norm_mul, nh, one_mul, norm_sub_rev]
  exact (norm_gridPhase_sub_le ..).trans_eq (by rw [← mul_sub, abs_mul, abs_neg, ← mul_assoc])

theorem shiftResidual_model {H : Point → ℂ} (h : ℝ)
    (frame : UnitSquare) (c : ℂ) (z : Point) :
    let err := fun p => ‖H p - columnPhase frame c p‖
    shiftResidual H h (fun _ => Real.sin frame.angle) z ≤ err (z + (0, h)) + err z := by
  intro err
  apply (norm_sub_le_norm_sub_add_norm_sub _ (columnPhase frame c (z + (0, h))) _).trans
  apply add_le_add le_rfl
  rw [columnPhase_shift, ← sub_mul, norm_mul, norm_gridPhase, mul_one, norm_sub_rev]

theorem shift_integral {f : Point → ℝ} (nf : ∀ p, 0 ≤ f p)
    {z a : Point} {r R : ℝ} (int : ∀ y s, IntegrableOn f (box y s))
    (ha : z + a ∈ box z (R - r)) :
    IntegrableOn (fun p => f (p + a)) (box z r) ∧
    (∫ p in box z r, f (p + a)) ≤ ∫ p in box z R, f p := by
  have sub : box (z + a) r ⊆ box z R := by
    simpa only [add_sub_cancel] using (box_overlap (R := r) ha)
  have cmp := setIntegral_mono_set (int z R) (ae_of_all _ nf) (Filter.Eventually.of_forall sub)
  constructor
  · let : (volume : Measure Point).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have eq : (fun p => p + a) ⁻¹' box (z + a) r = box z r := by
      ext p
      simp [mem_box_iff]
    rw [← eq]
    exact ((measurePreserving_add_right volume a).restrict_preimage_emb
      (Homeomorph.addRight a).measurableEmbedding _).integrable_comp_of_integrable
        (int _ _)
  · rw [integral_box_translate z r]
    rw [integral_box_translate (z + a) r] at cmp
    simpa only [add_right_comm z a] using cmp

end SquarePacking.WastedSpace.SharpWaste
