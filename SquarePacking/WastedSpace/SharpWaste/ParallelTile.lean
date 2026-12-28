module

public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing a tile with the parallel square at its center

Both domains have area one. The smallest axis-parallel square containing
both has excess area at most three times the absolute angle. This controls
the change of domain even for a merely measurable test.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The upright unit square, with the same center in the reference frame. -/
def parallelBox (q : UnitSquare) : Set Point := box q.center (1 / 2)

theorem area_parallelBox (q : UnitSquare) : volume.real (parallelBox q) = 1 := by
  rw [parallelBox, area_box _ (by norm_num)]
  norm_num

private theorem tile_subset_outer (q : UnitSquare) :
    q.openTile ⊆ box q.center ((1 + |Real.sin q.angle|) / 2) := by
  intro p hp
  have h := q.openTile_subset_closedTile hp
  have hx : |(q.coord p).1| ≤ 1 / 2 := abs_le.mpr h.1
  have hy : |(q.coord p).2| ≤ 1 / 2 := abs_le.mpr h.2
  have c := Real.abs_cos_le_one q.angle
  have term {x : ℝ} (h : |x| ≤ 1 / 2) (t : ℝ) : |x * t| ≤ 1 / 2 * |t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [← q.verticalLine_coord p, mem_box_iff]
  simp only [UnitSquare.verticalLine]
  constructor
  · rw [show q.center.1 + (q.coord p).1 * Real.cos q.angle - (q.coord p).2 * Real.sin q.angle -
      q.center.1 = (q.coord p).1 * Real.cos q.angle - (q.coord p).2 * Real.sin q.angle by ring]
    exact (abs_sub ..).trans ((add_le_add (term hx _) (term hy _)).trans (by linarith))
  · rw [show q.center.2 + (q.coord p).1 * Real.sin q.angle + (q.coord p).2 * Real.cos q.angle -
      q.center.2 = (q.coord p).1 * Real.sin q.angle + (q.coord p).2 * Real.cos q.angle by ring]
    exact (abs_add_le ..).trans ((add_le_add (term hx _) (term hy _)).trans (by linarith))

/-- Comparing the same integrand on the actual and parallel squares
requires no smoothness. In particular the argument can be used on a
bounded derivative without translating its argument. -/
theorem integral_parallelBox_le (q : UnitSquare) {f : Point → ℂ} {D : ℝ}
    (hf : IntegrableOn f (box q.center 1)) (hd : 0 ≤ D)
    (bound : ∀ p ∈ box q.center 1, ‖f p‖ ≤ D) :
    ‖(∫ p in q.openTile, f p) - ∫ p in parallelBox q, f p‖ ≤ 6 * D * |q.angle| := by
  let r := (1 + |Real.sin q.angle|) / 2
  let S := box q.center r
  have hs := Real.abs_sin_le_one q.angle
  have sub : S ⊆ box q.center 1 := box_mono _ (by unfold r; linarith)
  have fin : volume S ≠ ⊤ := (compact_box _ _).measure_ne_top
  have error {T : Set Point} (m : MeasurableSet T) (h : T ⊆ S) (area : volume.real T = 1) :
      ‖(∫ p in S, f p) - ∫ p in T, f p‖ ≤ D * (3 * |q.angle|) := by
    rw [← setIntegral_sdiff m (hf.mono_set sub) h]
    apply (norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt
      (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr fin))
      (fun p hp => bound p (sub hp.1))).trans
    apply mul_le_mul_of_nonneg_left _ hd
    rw [measureReal_sdiff h m fin, area, area_box _ (show 0 ≤ r by unfold r; positivity)]
    unfold r
    nlinarith [Real.abs_sin_le_abs (x := q.angle), abs_nonneg (Real.sin q.angle)]
  have a := error q.isOpen_openTile.measurableSet (tile_subset_outer q)
    (by simp [measureReal_def])
  have b := error (measurableSet_box _ _) (box_mono q.center
    (show 1 / 2 ≤ r by unfold r; linarith [abs_nonneg (Real.sin q.angle)])) (area_parallelBox q)
  rw [norm_sub_rev] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ p in S, f p) _).trans
    ((add_le_add a b).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste
