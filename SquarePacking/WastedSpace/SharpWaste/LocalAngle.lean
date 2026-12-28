module

public import SquarePacking.WastedSpace.SharpWaste.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local control at the reference angle

The two estimates hold on every square with half-side at least one,
provided the larger square has little waste and the center lies on
a tile near the grid. The last theorem specializes to the scales in (A1).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

/-- An arbitrary buffered square. Only the branch requires waste on a larger square. -/
theorem exists_box_reference_estimate :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {r s R : ℝ}, 1 ≤ r → r ≤ s → s + 2 ≤ R → boxWaste tile z R ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let a := angleError tile (referenceAngle tile z r)
      (∀ j, (box z s ∩ (tile j).closedTile).Nonempty → (tile j).inclination ≤ Real.pi / 8) ∧
      (∫ p in box z r, a p) ≤ C * r * boxWaste tile z r ∧
      (∫ p in box z r, a p ^ 2) ≤ C * boxWaste tile z r := by
  obtain ⟨τ, hτ, branch⟩ := exists_angle_branch.{u}
  obtain ⟨C, hC, est⟩ := exists_angle_moments.{u}
  refine ⟨C, min τ 1, hC, by positivity, ?_⟩
  intro ι tile hd z r s R hr hs hR low i hi small
  have arc := branch tile hd z (by linarith : 0 ≤ s) hR (le_min_iff.mp low).1 i hi small
  have hk := (boxWaste_mono tile z (by linarith : r ≤ R)).trans (le_min_iff.mp low).2
  exact ⟨arc, est tile hd z hr hk fun j meet =>
    arc j (meet.mono (inter_subset_inter (box_mono z hs) Subset.rfl))⟩

/-- Reference-angle estimate (A1). The constants are uniform over the family of
tiles, the center, the scale and the multiplier. The error vanishes in gaps. -/
theorem local_angle_estimate :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 →
      boxWaste tile z (100 * M / e) ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let r := 20 * M / e
      let a := angleError tile (referenceAngle tile z r)
      (∀ j, (box z (r + 100) ∩ (tile j).closedTile).Nonempty →
        (tile j).inclination ≤ Real.pi / 8) ∧
      e * (∫ p in box z r, a p) + (∫ p in box z r, a p ^ 2) ≤
        C * M * boxWaste tile z (100 * M / e) := by
  obtain ⟨A, η, hA, hη, est⟩ := exists_box_reference_estimate.{u}
  refine ⟨21 * A, η, by positivity, hη, ?_⟩
  intro ι tile hd z M e hM he he' low i hi small r a
  have hr : 200 ≤ r := (le_div_iff₀ he).mpr (by linarith)
  have hR : 100 * M / e = 5 * r := by unfold r; ring
  have scale : e * r = 20 * M := by unfold r; field_simp
  obtain ⟨arc, l₁, l₂⟩ := est tile hd z (by linarith : 1 ≤ r)
    (by linarith : r ≤ r + 100) (by linarith : r + 100 + 2 ≤ 100 * M / e) low i hi small
  refine ⟨arc, (add_le_add (mul_le_mul_of_nonneg_left l₁ he.le) l₂).trans ?_⟩
  have factor : e * (A * r) + A ≤ 21 * A * M := by
    nlinarith only [congrArg (A * ·) scale,
      mul_le_mul_of_nonneg_left (show 1 ≤ M by linarith) hA.le]
  rw [← mul_assoc e, ← add_mul]
  exact mul_le_mul factor (boxWaste_mono tile z (by linarith))
    (boxWaste_nonneg ..) (by
      have : 0 < M := by linarith
      positivity)

end SquarePacking.WastedSpace.SharpWaste
