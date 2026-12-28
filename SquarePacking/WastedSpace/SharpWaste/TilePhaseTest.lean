module

public import SquarePacking.WastedSpace.SharpWaste.PhaseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning the two-phase test to the original tile

At every covered point compare the two phases with the constants
from the matching parallel square. The test densities stay fixed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem verticalPhase_center_le (q : UnitSquare) {p : Point} (hp : p ∈ q.openTile) :
    ‖q.verticalPhase p - gridPhase (q.center.2 - 1 / 2)‖ ≤ 2 * Real.pi * |q.angle| := by
  apply (norm_gridPhase_sub_le ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := q.openTile_subset_closedTile hp
  have hx : |(q.coord p).1| ≤ 1 / 2 := abs_le.mpr h.1
  have hy : |(q.coord p).2| ≤ 1 / 2 := abs_le.mpr h.2
  have eq : q.verticalLift p - (q.center.2 - 1 / 2) =
      (q.coord p).1 * Real.sin q.angle + (q.coord p).2 * (Real.cos q.angle - 1) := by
    have id := congrArg Prod.snd (q.verticalLine_coord p)
    simp only [UnitSquare.verticalLine] at id
    unfold UnitSquare.verticalLift
    linarith
  have c := Real.abs_cos_sub_cos_le q.angle 0
  rw [Real.cos_zero, sub_zero] at c
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx Real.abs_sin_le_abs (abs_nonneg _) (by norm_num))
    (mul_le_mul hy c (abs_nonneg _) (by norm_num))).trans_eq (by ring)

variable {R e : ℝ} {a b : ℝ → ℂ}

theorem tile_phase_comparison (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (q : UnitSquare) {F G : Point → ℂ} (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1)
    (inside : ∀ p ∈ q.openTile, F p = q.swapAxes.verticalPhase p.swap ∧ G p = q.verticalPhase p) :
    ‖(∫ p in q.openTile, phaseTest a b p (F p) (G p)) - ∫ p in parallelBox q, weightedMode a b p‖ ≤
      (8 * Real.pi + 24) * e ^ 2 * |q.angle| := by
  let X := gridPhase (q.center.1 - 1 / 2)
  let Y := gridPhase (q.center.2 - 1 / 2)
  let f := fun p => phaseTest a b p X Y
  have hx : ‖X‖ ≤ 1 := (norm_gridPhase _).le
  have hy : ‖Y‖ ≤ 1 := (norm_gridPhase _).le
  have fi {s : Set Point} (fin : volume s ≠ ⊤) : IntegrableOn f s :=
    integrableOn_phaseTest ha hb measurable_const measurable_const (fun _ => hx) (fun _ => hy) fin
  have sub := integral_parallelBox_le q (fi (compact_box _ _).measure_ne_top)
    (by positivity : 0 ≤ 4 * e ^ 2) (fun p _ => phaseTest_le ha hb p hx hy)
  have point (p : Point) (hp : p ∈ q.openTile) :
      ‖phaseTest a b p (F p) (G p) - f p‖ ≤ 8 * Real.pi * e ^ 2 * |q.angle| := by
    have one : ‖F p - X‖ ≤ 2 * Real.pi * |q.angle| := by
      rw [(inside p hp).1]
      have m : p.swap ∈ q.swapAxes.openTile := by simpa using hp
      simpa only [X, UnitSquare.swapAxes, Prod.fst_swap, Prod.snd_swap, abs_neg] using
        verticalPhase_center_le q.swapAxes m
    have two : ‖G p - Y‖ ≤ 2 * Real.pi * |q.angle| := by
      rw [(inside p hp).2]
      exact verticalPhase_center_le q hp
    apply (phaseTest_diff ha hb p hx (hg p)).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add one two) (by positivity :
      0 ≤ 2 * e ^ 2)).trans_eq (by ring)
  have fin : volume q.openTile < ⊤ := by simp
  have moved := norm_setIntegral_le_of_norm_le_const (f := fun p =>
    phaseTest a b p (F p) (G p) - f p) fin point
  rw [integral_sub (integrableOn_phaseTest ha hb mf mg hf hg fin.ne) (fi fin.ne),
    measureReal_def, q.volume_openTile, ENNReal.toReal_one, mul_one] at moved
  rw [← parallel_diagonal_identity ha hb q]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ p in q.openTile, f p) _).trans
    ((add_le_add moved sub).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste
