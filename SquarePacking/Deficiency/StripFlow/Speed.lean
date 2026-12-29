module

public import SquarePacking.WastedSpace.SharpWaste.WindowDensity
public import SquarePacking.WastedSpace.SharpWaste.FieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling speed even in gaps

The taper vanishes before the signed angle can turn back on the cap.
Compare the two smoothed components with the same nearby tile. If
there is no such tile the smoothing integral vanishes. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

private theorem slope_control {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (q : UnitSquare) : |slopeWeight δ q| ≤ 4 * |signedCap δ q| := by
  rcases le_total q.inclination δ with h | h
  · rw [signedCap_eq hs h, q.abs_signedAngle]
    exact (slopeWeight_le_cap hp hs q).trans (by rw [min_eq_left h])
  rw [slopeWeight_zero hp h, abs_zero]
  positivity

theorem signed_speed :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ p,
      |capVelocity tile δ p| ≤ 4 * |signedField tile δ p| + C * windowDensity tile p := by
  obtain ⟨A, pa, near⟩ := exists_near_capField_error
  obtain ⟨B, pb, comp⟩ := exists_near_component_error (by norm_num : (0 : ℝ) < 40)
  refine ⟨4 * A + B, by positivity, ?_⟩
  intro ι tile hd δ hp hs p
  have nw : 0 ≤ windowDensity tile p := ENNReal.toReal_nonneg
  by_cases h : ∃ i, (disk p 4 ∩ (tile i).closedTile).Nonempty
  · obtain ⟨i, hi⟩ := h
    have field : |signedField tile δ p - signedCap δ (tile i)| ≤ A * windowDensity tile p :=
      (Complex.abs_re_le_norm (capField tile δ p - capVector δ (tile i))).trans
        ((near tile hd hp hs i p hi).trans
          (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity tile p) pa.le))
    have vel : |capVelocity tile δ p - slopeWeight δ (tile i)| ≤ B * windowDensity tile p :=
      (comp tile hd hp hs (slopeWeight δ) (fun q => (abs_slopeWeight_le hp q).trans
        (by linarith)) (slopeWeight_lipschitz hp hs) i p hi).trans
          (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity tile p) pb.le)
    rw [abs_sub_comm] at field
    linarith only [slope_control hp hs (tile i),
      (abs_sub_abs_le_abs_sub ..).trans field, (abs_sub_abs_le_abs_sub ..).trans vel]
  have zero : capVelocity tile δ p = 0 := by
    change (∫ z, tileField tile (slopeWeight δ ∘ tile) z * angleKernel (p - z)) = 0
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro z
    by_cases hz : angleKernel (p - z) = 0
    · exact mul_eq_zero_of_right _ hz
    have mem : z ∈ disk p 4 :=
      (disk_mono p (by norm_num : (1 : ℝ) / 200 ≤ 4)) (angleKernel_support p hz)
    exact mul_eq_zero_of_left (tileField_of_outside tile _ fun i hi =>
      h ⟨i, z, mem, (tile i).openTile_subset_closedTile hi⟩) _
  rw [zero, abs_zero]
  positivity

end SquarePacking.Deficiency.StripFlow
