module

public import SquarePacking.WastedSpace.SharpWaste.MovingMean
public import SquarePacking.WastedSpace.SharpWaste.LocalGaps
public import SquarePacking.Fourier.DiagonalRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Lipschitz cutoff for small-angle energy

At inclination x up to 4u give a tile its full weight x². Taper the
square root of the weight to zero at 8u. This makes the cost of moving
the weight through distance 1/u bounded by a constant times waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def tent (u x : ℝ) : ℝ := max 0 (min x (8 * u - x))

theorem tent_bounds {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : 0 ≤ tent u x ∧ tent u x ≤ 4 * u := by
  refine ⟨le_max_left .., max_le (by positivity) ?_⟩
  rcases le_total x (4 * u) with h | h
  · exact (min_le_left ..).trans h
  · exact (min_le_right ..).trans (by linarith)

theorem tent_sq_diff {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    |tent u x ^ 2 - tent u y ^ 2| ≤ 8 * u * |x - y| := by
  have h : |tent u x - tent u y| ≤ |x - y| := by
    apply (abs_max_sub_max_le_max ..).trans
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    apply (abs_min_sub_min_le_max ..).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm y, max_self]
  obtain ⟨a,b⟩ := tent_bounds hu x
  obtain ⟨c,d⟩ := tent_bounds hu y
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg a c)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by positivity)

variable {n : ℕ} {L : ℝ}

def taper (P : Packing (Fin n) L L) (u : ℝ) : Point → ℝ :=
  P.weightDensity (fun i => tent u (P.tile i).inclination ^ 2)

theorem taper_nonneg (P : Packing (Fin n) L L) (u : ℝ) (p : Point) : 0 ≤ taper P u p := by
  unfold taper Packing.weightDensity
  exact Finset.sum_nonneg fun i _ => indicator_nonneg
    (fun _ _ => sq_nonneg (tent u (P.tile i).inclination)) p

theorem taper_mem (P : Packing (Fin n) L L) {u : ℝ} {i : Fin n} {z : Point}
    (hi : z ∈ (P.tile i).openTile) (h : (P.tile i).inclination ≤ 4 * u) :
    taper P u z = (P.tile i).inclination ^ 2 := by
  rw [taper, P.weightDensity_of_mem _ hi, tent, min_eq_left (by linarith),
    max_eq_right (P.tile i).inclination_nonneg]

theorem taper_le (P : Packing (Fin n) L L) (u : ℝ) :
    taper P u ≤ P.smallAngleDensity (8 * u) := by
  apply P.weightDensity_mono
  intro i
  dsimp only
  split
  · have hi := (P.tile i).inclination_nonneg
    exact pow_le_pow_left₀ (le_max_left ..) (max_le hi (min_le_left ..)) 2
  · rename_i h
    have le : min (P.tile i).inclination (8 * u - (P.tile i).inclination) ≤ 0 :=
      (min_le_right ..).trans (by linarith)
    simp [tent, max_eq_left le]

theorem taper_on_completion (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {u : ℝ} (hu : 0 ≤ u) {z : Point} {i} (hi : z ∈ (P.pinwheelCompletion i).openTile) :
    taper P u z = tent u (P.pinwheelCompletion i).inclination ^ 2 := by
  cases i with
  | inl j => exact P.weightDensity_of_mem _ hi
  | inr j =>
    have miss (k) : z ∉ (P.tile k).openTile := fun h =>
      disjoint_left.mp (P.pinwheelCompletion_disjoint hl hl
        (show Sum.inl k ≠ Sum.inr j by simp)) h hi
    have zero : (P.pinwheelCompletion (.inr j)).inclination = 0 :=
      gridSquare_inclination (j.1.gridIndex j.2)
    rw [taper, P.weightDensity_of_outside _ miss, zero]
    simp [tent, min_eq_left (by positivity : 0 ≤ 8 * u)]

theorem volume_pinwheel_gaps (P : Packing (Fin n) L L) (hl : 0 ≤ L) :
    volume (gaps P.pinwheelCompletion) = ENNReal.ofReal P.waste :=
  (measure_congr (gaps_ae (P.pinwheelCompletion_disjoint hl hl))).trans
    (P.volume_pinwheelCompletion_uncovered hl)

end SquarePacking.WastedSpace.SharpWaste
