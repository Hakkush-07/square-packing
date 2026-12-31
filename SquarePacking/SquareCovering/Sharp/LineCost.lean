module

public import SquarePacking.SquareCovering.Sharp.SignedDrift

/-! # Integrated variation for a finite selection with multiplicity -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*}

def defect (tile : ι → UnitSquare) (s : Finset ι) (p : Point) :=
  |1 - selectedDensity tile s (fun _ => 1) p|

theorem int_defect (tile : ι → UnitSquare) (s : Finset ι) (R : ℝ) :
    IntegrableOn (defect tile s) (box 0 R) :=
  ((integrableOn_const (C := (1 : ℝ)) (compact_box 0 R).measure_ne_top).sub
    (integral_selectedDensity tile s (fun _ => 1)).1.integrableOn).abs

theorem abs_drift (tile : ι → UnitSquare) (s : Finset ι) (R : ℝ) :
    IntegrableOn (fun p => |lineDrift tile s p|) (box 0 R) ∧
    (∫ p in box 0 R, |lineDrift tile s p|) ≤
      (∫ p in box 0 R, defect tile s p) + ∑ i ∈ s, |(tile i).angle| := by
  have hi : IntegrableOn (fun p => |lineDrift tile s p|) (box 0 R) :=
    ((integrableOn_const (C := (1 : ℝ)) (compact_box 0 R).measure_ne_top).sub
      (integral_selectedDensity tile s (fun i => Real.cos (tile i).angle)).1.integrableOn).abs
  obtain ⟨iw, sum⟩ := integral_selectedDensity tile s (fun i => |(tile i).angle|)
  have idf := int_defect tile s R
  refine ⟨hi, ?_⟩
  apply le_trans _ (add_le_add le_rfl ((setIntegral_le_integral (s := box 0 R) iw
    (ae_of_all _ (selectedDensity_nonneg tile s (fun _ => abs_nonneg _)))).trans_eq sum))
  rw [← integral_add idf iw.integrableOn]
  apply integral_mono hi (idf.add iw.integrableOn)
  intro p
  apply (abs_sub_le 1 (selectedDensity tile s (fun _ => 1) p) _).trans
  apply add_le_add le_rfl
  unfold selectedDensity
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hit : p ∈ (tile i).openTile
  · simpa only [forwardRate, indicator_of_mem hit, Real.cos_zero, zero_sub, abs_neg] using
      Real.abs_cos_sub_cos_le 0 (tile i).angle
  simp [forwardRate, hit]

theorem line_cost (tile : ι → UnitSquare) (s : Finset ι) (R : ℝ) :
    IntegrableOn (lineCost tile s R) (spanI R) ∧
    (∫ x in spanI R, lineCost tile s R x) ≤
      2 * Real.pi * ((∫ p in box 0 R, defect tile s p) + ∑ i ∈ s, |(tile i).angle|) +
        8 * ∑ i ∈ s, |(tile i).angle| := by
  obtain ⟨hi, dr⟩ := abs_drift tile s R
  rw [IntegrableOn, restrict_centered_box] at hi
  rw [restrict_centered_box, integral_prod _ hi] at dr
  rw [← restrict_centered_box] at dr
  have ij (i) (_ : i ∈ s) : IntegrableOn (jumpCost (tile i)) (spanI R) :=
    (integrable_jumpCost _).integrableOn
  have idr := hi.integral_prod_left.const_mul (2 * Real.pi)
  have ijump := integrable_finsetSum s ij
  refine ⟨idr.add ijump, ?_⟩
  unfold lineCost
  change (∫ x in spanI R, 2 * Real.pi * (∫ t in spanI R, |lineDrift tile s (x, t)|) +
    ∑ i ∈ s, jumpCost (tile i) x) ≤ _
  rw [integral_add idr ijump, integral_const_mul, integral_finsetSum s ij, Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left dr (by positivity)) (Finset.sum_le_sum ?_)
  intro i _
  exact (setIntegral_le_integral (integrable_jumpCost _) (ae_of_all _ (jumpCost_nonneg _))).trans
    (integral_jumpCost_le _)

end SquarePacking.SquareCovering.Sharp
