module

public import SquarePacking.WastedSpace.SharpWaste.AngleWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common signed angle in a square with little waste

Measure distance from the second tile on the orientation circle. Testing
its smoothed field on both tiles eliminates the unknown mean, with no
dependence on the distance between the tiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

/-- The angular diameter of all whole tiles in a square is controlled by its waste budget. -/
theorem exists_orientationDist_box_bound :
    ∃ C > (0 : ℝ), ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {R : ℝ}, 0 < R → ∀ i j, (tile i).closedTile ⊆ box z R →
      (tile j).closedTile ⊆ box z R →
      orientationDist (tile i).angle (tile j).angle ≤ C * boxWaste tile z R := by
  obtain ⟨A, hA, bound⟩ := exists_angleAverage_bound.{u}
  refine ⟨6 * A, by positivity, ?_⟩
  intro ι tile hd z R hR i j hi hj
  let α := (tile j).angle
  have hc : (0 : ℝ) ∈ Icc 0 (Real.pi / 4) := ⟨le_rfl, by positivity⟩
  have hf := smooth_angleAverage hd α hc
  have hw : IntegrableOn (fun p => A * wasteAt tile p) (box z R) :=
    (integrableOn_wasteAt tile z R).const_mul A
  have test (k) (inside : (tile k).closedTile ⊆ box z R) :
      |angleWeight α 0 (tile k) - boxMean z R (angleAverage tile α 0)| ≤
        3 * (A * boxWaste tile z R) := by
    have h := tile_mean_error hf hR hw (fun p => mul_nonneg hA.le (wasteAt_nonneg tile p))
      (fun p _ => (bound tile hd α hc p).1) (tile k) inside
      (fun p hp => (bound tile hd α hc p).2 k hp)
    rwa [integral_const_mul] at h
  have h₁ := (abs_le.mp (test i hi)).2
  have h₂ := (abs_le.mp (test j hj)).1
  rw [show angleWeight α 0 (tile j) = 0 by simp [angleWeight, α, orientationDist]] at h₂
  rw [angleWeight, sub_zero] at h₁
  change orientationDist (tile i).angle α ≤ _
  linarith only [h₁, h₂]

/-- A tile near the grid fixes a common signed branch for all tiles meeting the inner box. -/
theorem exists_angle_branch :
    ∃ η > (0 : ℝ), ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {s R : ℝ}, 0 ≤ s → s + 2 ≤ R → boxWaste tile z R ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      ∀ j, (box z s ∩ (tile j).closedTile).Nonempty → (tile j).inclination ≤ Real.pi / 8 := by
  obtain ⟨C, hC, cmp⟩ := exists_orientationDist_box_bound.{u}
  refine ⟨Real.pi / 16 / C, by positivity, ?_⟩
  intro ι tile hd z s R hs hR low i hi small j meet
  have center : z ∈ box z s := mem_box_iff.mpr (by simp [hs])
  have diff := (abs_inclination_sub_le (tile j) (tile i)).trans
    (cmp tile hd z (by linarith : 0 < R) j i (tile_inside_box hR _ meet)
      (tile_inside_box hR _ ⟨z, center, hi⟩))
  have cost := (le_div_iff₀' hC).mp low
  linarith only [(abs_le.mp diff).2, small, cost]

end SquarePacking.WastedSpace.SharpWaste
