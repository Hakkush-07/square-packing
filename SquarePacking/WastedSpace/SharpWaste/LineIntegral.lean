module

public import SquarePacking.WastedSpace.SharpWaste.TileSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the line variation bound over a square

The continuous term is charged once to the gaps and once to the
sum of the angle errors. Each projected pair of lateral edges costs
at most eight times the corresponding angle error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Longitudinal or transverse interval of the centered square. -/
def spanI (R : ℝ) : Set ℝ := Icc (-R) R

theorem centered_box (R : ℝ) : box 0 R = spanI R ×ˢ spanI R := by
  simp [box, spanI]

theorem restrict_centered_box (R : ℝ) :
    (volume : Measure Point).restrict (box 0 R) =
      (volume.restrict (spanI R)).prod (volume.restrict (spanI R)) := by
  rw [centered_box, Measure.volume_eq_prod, Measure.prod_restrict]

theorem length_spanI {R : ℝ} (hr : 0 ≤ R) : volume.real (spanI R) = 2 * R := by
  simpa [spanI] using length_side 0 hr

variable {ι : Type*} {tile : ι → UnitSquare}

theorem integrableOn_lineDrift
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (R : ℝ) : IntegrableOn (lineDrift tile s) (box 0 R) := by
  have hm : Measurable (lineDrift tile s) :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun i _ => measurable_forwardRate (tile i))
  refine (integrableOn_const (C := (2 : ℝ)) (compact_box 0 R).measure_ne_top).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (drift_bounds hd s p).1]
  exact (drift_bounds hd s p).2

theorem integral_drift_le
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (R : ℝ)
    (cover : ∀ p ∈ box 0 R, ∀ i, p ∈ (tile i).openTile → i ∈ s) :
    (∫ p in box 0 R, lineDrift tile s p) ≤
      volume.real (box 0 R ∩ gaps tile) + ∑ i ∈ s, |(tile i).angle| := by
  obtain ⟨iw, sum⟩ := integral_selectedDensity tile s (fun i => |(tile i).angle|)
  have ig : IntegrableOn ((gaps tile).indicator (fun _ => (1 : ℝ))) (box 0 R) :=
    (integrableOn_const (compact_box 0 R).measure_ne_top).indicator (measurable_gaps tile)
  have cmp := setIntegral_mono_on (integrableOn_lineDrift hd s R) (ig.add iw.integrableOn)
    (measurableSet_box 0 R) (fun p hp => drift_le_cost hd s p (cover p hp))
  simp only [Pi.add_apply] at cmp
  rw [integral_add ig iw.integrableOn, setIntegral_indicator (measurable_gaps tile),
    setIntegral_const, smul_eq_mul, mul_one] at cmp
  exact cmp.trans (add_le_add le_rfl ((setIntegral_le_integral iw
    (ae_of_all _ (selectedDensity_nonneg tile s (fun _ => abs_nonneg _)))).trans_eq sum))

/-- An integrable majorant for the variation on all lines, with its total cost. -/
theorem integral_lineBudget_le
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (R : ℝ)
    (cover : ∀ p ∈ box 0 R, ∀ i, p ∈ (tile i).openTile → i ∈ s) :
    IntegrableOn (lineBudget tile s R) (spanI R) ∧
    (∫ x in spanI R, lineBudget tile s R x) ≤
      2 * Real.pi * (volume.real (box 0 R ∩ gaps tile) + ∑ i ∈ s, |(tile i).angle|) +
        8 * ∑ i ∈ s, |(tile i).angle| := by
  have dr := integral_drift_le hd s R cover
  have hi := integrableOn_lineDrift hd s R
  rw [IntegrableOn, restrict_centered_box] at hi
  rw [restrict_centered_box, integral_prod _ hi] at dr
  have ij (i) (_ : i ∈ s) : IntegrableOn (jumpCost (tile i)) (spanI R) :=
    (integrable_jumpCost _).integrableOn
  have idr := hi.integral_prod_left.const_mul (2 * Real.pi)
  have ijump := integrable_finsetSum s ij
  refine ⟨idr.add ijump, ?_⟩
  unfold lineBudget
  change (∫ x in spanI R, 2 * Real.pi * (∫ t in spanI R, lineDrift tile s (x, t)) +
    ∑ i ∈ s, jumpCost (tile i) x) ≤ _
  rw [integral_add idr ijump, integral_const_mul, integral_finsetSum s ij, Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left dr (by positivity)) (Finset.sum_le_sum ?_)
  intro i _
  exact (setIntegral_le_integral (integrable_jumpCost _) (ae_of_all _ (jumpCost_nonneg _))).trans
    (integral_jumpCost_le _)

end SquarePacking.WastedSpace.SharpWaste
