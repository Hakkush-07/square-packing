module

public import SquarePacking.WastedSpace.GridThreshold.Cells
public import SquarePacking.WastedSpace.GridThreshold.SmoothedMixed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The grid test with an independent inclination cutoff

Compare the periodic weight on cells of the integer grid, using ordinary
rigidity (slit width zero) for the oscillation of the tile weights. This
also works when the inclination cutoff is much smaller than the board excess.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

variable {n k : ℕ} {r t : ℝ}

private theorem unit_mass (hr : 0 ≤ r) (half : r ≤ 1 / 2)
    (i : Fin k × Fin k) :
    (∫ z in ((integerGrid k k).tile i).closedTile, extraSquareTest r z) = 1 := by
  have per : Function.Periodic (retainedWeight r) 1 :=
    fun y => by simp [retainedWeight, Int.fract_add_one]
  have unit (y : ℝ) : (∫ z in Icc y (y+1), retainedWeight r z) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : y ≤ y+1),
      per.intervalIntegral_add_eq y 0, zero_add, integral_retainedWeight_one hr (by linarith)]
  change (∫ z in (gridSquare ((i.1.val : ℤ), (i.2.val : ℤ))).closedTile, extraSquareTest r z) = 1
  rw [gridSquare_closed, Measure.volume_eq_prod]
  unfold extraSquareTest
  rw [setIntegral_prod_mul, unit, unit, mul_one]

/-- The cutoff starts changing immediately above zero, independently of r. -/
def tiltCutoff (t : ℝ) (q : UnitSquare) := min 1 (q.inclination / t)

theorem tiltCutoff_mem (ht : 0 < t) (q : UnitSquare) : tiltCutoff t q ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg q.inclination_nonneg ht.le), min_le_left ..⟩

theorem tiltCutoff_oscillation (ht : 0 < t) (q q' : UnitSquare) :
    |tiltCutoff t q - tiltCutoff t q'| ≤
      |AboveInt.slitInclination 0 q - AboveInt.slitInclination 0 q'| / t := by
  simp only [AboveInt.slitInclination, mul_zero, sub_zero,
    max_eq_right q.inclination_nonneg, max_eq_right q'.inclination_nonneg]
  have eq : |q.inclination / t - q'.inclination / t| = |q.inclination - q'.inclination| / t := by
    rw [← sub_div, abs_div, abs_of_pos ht]
  rw [← eq]
  simpa [tiltCutoff] using abs_min_sub_min_le_max (1 : ℝ) (q.inclination / t) 1 (q'.inclination / t)

private theorem low_deficit (hr : 0 ≤ r) (half : r ≤ 1 / 2) (ht : 0 < t)
    (q : UnitSquare) :
    (1 - tiltCutoff t q) * (1 - ∫ z in q.closedTile, extraSquareTest r z) ≤
      8 * r * (if q.inclination ≤ t then q.inclination ^ 2 else 0) := by
  split
  · have h := tiltCutoff_mem ht q
    exact (mul_le_mul_of_nonneg_left (AboveInt.one_sub_integral_extraSquareTest_le_sq q hr half)
      (sub_nonneg.mpr h.2)).trans (mul_le_of_le_one_left (by positivity)
        (sub_le_self _ h.1))
  · rename_i h
    simp [tiltCutoff, min_eq_left ((one_le_div ht).mpr (lt_of_not_ge h).le)]

private theorem weight_bound (hr : r ≤ 1 / 2) (z : Point) : |extraSquareTest r z| ≤ 4 := by
  have b (x : ℝ) : |retainedWeight r x| ≤ 2 := by
    unfold retainedWeight
    split
    · rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 - r)),
        inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    · norm_num
  rw [extraSquareTest, abs_mul]
  exact (mul_le_mul (b z.1) (b z.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Count the surplus over the grid using only the angular energy up to t.
The error is proportional to r even when t is much smaller than r. -/
theorem grid_energy_balance :
    ∃ D > (0 : ℝ), ∀ {k n : ℕ} {r t : ℝ}, 0 ≤ r → r ≤ 1 / 2 → 0 < t →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 ≤
        8 * r * P.smallAngleEnergy t + D * r * P.waste / t := by
  obtain ⟨η, C, hη, hC, stab⟩ := AboveInt.exists_slit_orientation_stability.{0}
  refine ⟨24 * C * (diskArea 12).toReal + 1, by positivity, ?_⟩
  intro k n r t hr half ht P
  have ha : 0 ≤ (k : ℝ) + r := by positivity
  have small : r < 1 := by linarith
  have mw : Measurable (retainedWeight r) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have mh : Measurable (extraSquareTest r) := (mw.comp measurable_fst).mul (mw.comp measurable_snd)
  have cut := grid_cell_balance (σ := 0) (S := C / t) hr small.le P (extraSquareTest r) mh
    ⟨4, weight_bound half⟩ (AboveInt.extraSquareTest_nonneg small)
    (fun _ hz => (by norm_num : (1:ℝ) / 2 ≤ 1).trans
      (AboveInt.one_le_extraSquareTest_of_notMem_slitSet hr small hz))
    (fun _ => integral_abs_extraSquareTest_tile _ hr half) (by positivity) (by positivity)
    (tiltCutoff t) (tiltCutoff_mem ht) (fun q hq => by simp [tiltCutoff, hq])
    (fun z i j hi hj => by
      have h := stab _ P.pinwheelCompletion (P.pinwheelCompletion_disjoint ha ha)
        le_rfl hη.le z i j hi hj
      exact (tiltCutoff_oscillation ht _ _).trans
        ((div_le_div_of_nonneg_right h ht.le).trans_eq (by ring)))
  simp only [integral_extraSquareTest k hr small, unit_mass hr half,
    sub_self, abs_zero, Finset.sum_const_zero, add_zero] at cut
  refine cut.trans (add_le_add ?_ ?_)
  · rw [Packing.smallAngleEnergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => low_deficit hr half ht (P.tile i)
  · have hw := P.waste_nonneg ha ha
    calc
      _ ≤ 24 * r * (C / t) * (diskArea 12).toReal * P.waste :=
        mul_le_mul_of_nonneg_left (nonSlitWaste_le_waste P ha 0) (by positivity)
      _ = 24 * C * (diskArea 12).toReal * r * P.waste / t := by ring
      _ ≤ _ := by gcongr; linarith

end SquarePacking.WastedSpace.TiltScales
