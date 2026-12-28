module

public import SquarePacking.WastedSpace.SharpWaste.MovingMean
public import SquarePacking.WastedSpace.SharpWaste.SignedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of the reference angle at the center

One integrable function controls both the center tile and, below half
the cap, the signed component used for straight lines. It does not
depend on a choice of tile at a shared boundary or on the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Moving the center costs one power of the radius. This estimate uses
the uncovered area of the whole plane and does not require small local waste. -/
theorem exists_center_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      volume (⋃ i, (tile i).closedTile)ᶜ ≠ ⊤ → ∀ {r : ℝ}, 1 ≤ r →
      ∃ D : Point → ℝ, Integrable D ∧ (∀ z, 0 ≤ D z) ∧
      (∫ z, D z) ≤ C * r * (volume (⋃ i, (tile i).closedTile)ᶜ).toReal ∧
      ∀ z i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 8 →
        |(tile i).signedAngle - referenceAngle tile z r| ≤ D z ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (tile i).inclination ≤ δ / 2 →
        |signedField tile δ z - referenceAngle tile z r| ≤ D z := by
  obtain ⟨A, hA, bound⟩ := exists_angleAverage_bound.{0}
  obtain ⟨B, hB, signed⟩ := exists_signedField_error
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨(2 * A + B) * b + 1, by positivity, ?_⟩
  intro ι tile hd fin r hr
  obtain ⟨hw, cost⟩ := integral_wasteAt tile fin
  have field := bound tile hd (-(Real.pi / 8)) reference_offset_mem
  obtain ⟨im, mean⟩ := integral_mean_error (smooth_referenceField hd) (hw.const_mul A)
    (fun z => (field z).1) (by linarith : 0 < r)
  let diff := fun z => |referenceField tile z - referenceAngle tile z r|
  refine ⟨fun z => (A + B) * wasteAt tile z + diff z, (hw.const_mul (A + B)).add im,
    fun z => add_nonneg (mul_nonneg (by positivity) (wasteAt_nonneg tile z)) (abs_nonneg _), ?_, ?_⟩
  · change Integrable diff at im
    rw [integral_add (hw.const_mul (A + B)) im, integral_const_mul, cost]
    rw [integral_const_mul, cost] at mean
    apply (add_le_add le_rfl mean).trans
    let E := (volume (⋃ i, (tile i).closedTile)ᶜ).toReal
    have hE : 0 ≤ E := ENNReal.toReal_nonneg
    change (A + B) * (b * E) + r * (A * (b * E)) ≤ _
    calc
      _ ≤ r * ((A + B) * (b * E)) + r * (A * (b * E)) :=
        add_le_add (le_mul_of_one_le_left (by positivity) hr) le_rfl
      _ = (2 * A + B) * b * r * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by linarith)) hE
  · intro z i hi small
    have h := (field z).2 i hi
    rw [angleWeight_signed _ small, abs_sub_comm] at h
    have err := (abs_sub_le (tile i).signedAngle (referenceField tile z)
      (referenceAngle tile z r)).trans (add_le_add h le_rfl)
    have hwz := wasteAt_nonneg tile z
    constructor
    · exact err.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hwz) le_rfl)
    · intro δ hp hs half
      apply (abs_sub_le _ (tile i).signedAngle _).trans
      have hG : |signedField tile δ z - (tile i).signedAngle| ≤ B * wasteAt tile z :=
        signed tile hd hp hs i z hi half
      exact (add_le_add hG err).trans_eq (by unfold diff; ring)

end SquarePacking.WastedSpace.SharpWaste
