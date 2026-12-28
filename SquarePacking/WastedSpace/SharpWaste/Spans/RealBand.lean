module

public import SquarePacking.WastedSpace.SharpWaste.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # When the smoothed cap is a signed scalar

Small waste and small field magnitude force every tile meeting the
kernel to lie on the real branch, even if the center is uncovered.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

theorem scalar_band :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ p,
        ‖capField tile δ p‖ + C * wasteAt tile p < δ →
        ‖capField tile δ p‖ = |signedField tile δ p| := by
  obtain ⟨C,pc,near⟩ := exists_near_capField_error
  refine ⟨C,pc,?_⟩
  intro ι tile hd δ hp hs p low
  have zero : smoothComponent tile (crossCap δ) p = 0 := by
    change (∫ y, tileField tile (crossCap δ ∘ tile) y * angleKernel (p - y)) = 0
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    by_cases h : angleKernel (p - y) = 0
    · exact mul_eq_zero_of_right _ h
    apply mul_eq_zero_of_left
    by_cases hy : ∃ i, y ∈ (tile i).openTile
    · obtain ⟨i,hi⟩ := hy
      have meet : (disk p 4 ∩ (tile i).closedTile).Nonempty :=
        ⟨y,disk_mono p (by norm_num : (1 : ℝ) / 200 ≤ 4) (angleKernel_support p h),
          (tile i).openTile_subset_closedTile hi⟩
      have bound := near tile hd hp hs i p meet
      have le := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans bound)).1
      rw [norm_capVector hp hs] at le
      have small : min (tile i).inclination δ < δ := by linarith
      have tilt := (min_lt_iff.mp small).resolve_right (lt_irrefl _)
      rw [tileField_of_mem tile hd _ hi,Function.comp_apply,crossCap,ite_eq_left (tilt.le.trans hs)]
    exact tileField_of_outside tile _ (not_exists.mp hy)
  rw [capField,zero]
  exact Complex.norm_real _

end SquarePacking.WastedSpace.SharpWaste.Spans
