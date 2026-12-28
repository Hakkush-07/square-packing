module

public import SquarePacking.WastedSpace.SharpWaste.HorizontalTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a profile estimate to area and trace estimates

The bound is uniform over all heights and all subintervals for the
background convention at edges. The distance of the profile to a
constant is retained explicitly. Bounding that term is the separate
diagonal test in (A4).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

/-- Quantitative reduction of (A5) and (A6) to a single one-dimensional
error. The candidate constant can be chosen after fixing the packing. -/
theorem affine_error_from_profile :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 →
      boxWaste tile z (100 * M / e) ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      ∀ c : ℂ, let frame := profileFrame tile z M e
      let G := scaledPhase (rotatedPhase tile frame .vertical) e
      let D := C * M * boxWaste tile z (100 * M / e) + profileDistance G M c
      let err := affineError tile frame c
      (∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
        ∀ I ⊆ Icc (z.1 - M / e) (z.1 + M / e), e * (∫ x in I, err (x, y)) ≤ 2 * D) ∧
      e ^ 2 * (∫ p in box z (M / e), err p) ≤ 4 * M * D := by
  obtain ⟨C, η, hC, hη, variation⟩ := exists_profile_variation.{u}
  refine ⟨C, η, hC, hη, ?_⟩
  intro ι tile hd z M e hM he he' low i hi small c frame G D err
  have hm : 0 < M := by linarith
  obtain ⟨B, var, cost⟩ := variation tile hd z hM he he' low i hi small .vertical
  obtain ⟨g, ig, ng, area, pt⟩ := exists_trace_majorant hd frame hm he var c
  have major : (∫ x in spanI (2 * M), g x) ≤ D :=
    area.trans (add_le_add ((le_div_iff₀' he).mp cost) le_rfl)
  have cos : 1 / 2 ≤ Real.cos frame.angle := cos_referenceAngle_ge hd z (by
    change 0 < 20 * M / e
    positivity)
  have rows (y) (hy : y ∈ Icc (z.2 - M / e) (z.2 + M / e))
      (I : Set ℝ) (hI : I ⊆ Icc (z.1 - M / e) (z.1 + M / e)) :
      e * (∫ x in I, err (x, y)) ≤ 2 * D :=
    (horizontal_trace_le hd frame cos hm he ig ng pt y hy I hI).trans
      (mul_le_mul_of_nonneg_left major (by norm_num))
  refine ⟨rows, ?_⟩
  apply (area_of_traces (z := z) (K := 2 * D) hm he (integrableOn_affineError hd frame c _)
    (fun y hy => rows y hy _ Subset.rfl)).trans_eq
  ring

end SquarePacking.WastedSpace.SharpWaste
