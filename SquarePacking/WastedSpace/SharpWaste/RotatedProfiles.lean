module

public import SquarePacking.WastedSpace.SharpWaste.ScaledProfile
public import SquarePacking.WastedSpace.SharpWaste.LocalAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation and profile estimates for a rotated packing

Take the mean angle on the square of half-side 20M/e. For either
section direction, the square of half-side 3M/e has variation cost
O(MK/e). Its scaled phase differs from its longitudinal average by
O(M²K) in L¹. Both bounds vanish with the local waste K.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

/-- Unit square used only as a coordinate frame in (A2) and (A3). -/
def profileFrame {ι : Type*} (tile : ι → UnitSquare) (z : Point) (M e : ℝ) : UnitSquare :=
  ⟨z, referenceAngle tile z (20 * M / e)⟩

/-- One integrable function controls all longitudinal positions, including
tile boundaries. The upper bound on its integral is in physical units. -/
theorem exists_profile_variation :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 →
      boxWaste tile z (100 * M / e) ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      ∀ d : TransportDirection,
      let R := 3 * M / e
      let F := rotatedPhase tile (profileFrame tile z M e) d
      ∃ B, VariationBound F R B ∧
        (∫ x in spanI R, B x) ≤ C * M * boxWaste tile z (100 * M / e) / e := by
  obtain ⟨A, η, hA, hη, moments⟩ := exists_box_reference_estimate.{u}
  let C := 2 * Real.pi + (2 * Real.pi + 8) * (20 * A)
  refine ⟨C, η, by unfold C; positivity, hη, ?_⟩
  intro ι tile hd z M e hM he he' low i hi small d R F
  let r := 20 * M / e
  let K := boxWaste tile z (100 * M / e)
  have hK : 0 ≤ K := boxWaste_nonneg ..
  have hm : 0 < M := by linarith
  have hR : 0 < R := by unfold R; positivity
  have large : 200 ≤ r := (le_div_iff₀ he).mpr (by linarith)
  have ratio : 20 * R = 3 * r := by unfold R r; ring
  have ratio' : 100 * M / e = 5 * r := by unfold r; ring
  have mono : boxWaste tile z r ≤ K := boxWaste_mono tile z (by linarith)
  obtain ⟨_, first, _⟩ := moments tile hd z (by linarith : 1 ≤ r) le_rfl
    (by linarith : r + 2 ≤ 100 * M / e) low i hi small
  obtain ⟨B, var, bound⟩ := exists_rotated_variation hd (profileFrame tile z M e) d hR.le
    (by linarith : 2 * R + 2 ≤ r)
  refine ⟨B, var, bound.trans ?_⟩
  have h₁ := first.trans (mul_le_mul_of_nonneg_left mono
    (mul_nonneg hA.le (by linarith)))
  have h₂ : K ≤ M / e * K :=
    le_mul_of_one_le_left hK ((le_div_iff₀ he).mpr (by linarith))
  apply (add_le_add (mul_le_mul_of_nonneg_left (mono.trans h₂) (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * Real.pi + 8))).trans_eq
  unfold C r K
  ring

/-- The integrated total variation on physical lines (A3) and the L¹
error from the line averages on the scaled square (A2), in both directions. -/
theorem rotated_phase_estimates :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 →
      boxWaste tile z (100 * M / e) ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let R := 3 * M / e
      let K := boxWaste tile z (100 * M / e)
      let F := rotatedPhase tile (profileFrame tile z M e)
      let V := fun d => ∫⁻ x in spanI R, eVariationOn (fun t => F d (x, t)) (spanI R)
      let E := fun d => ∫ p in box 0 (3 * M), profileError (scaledPhase (F d) e) (3 * M) p
      V .horizontal + V .vertical ≤ ENNReal.ofReal (C * M * K / e) ∧
      E .horizontal + E .vertical ≤ 6 * C * M ^ 2 * K := by
  obtain ⟨A, η, hA, hη, variation⟩ := exists_profile_variation.{u}
  refine ⟨2 * A, η, by positivity, hη, ?_⟩
  intro ι tile hd z M e hM he he' low i hi small R K F V E
  have hm : 0 < M := by linarith
  have hK : 0 ≤ K := boxWaste_nonneg ..
  have each (d) : V d ≤ ENNReal.ofReal (A * M * K / e) ∧ E d ≤ 6 * A * M ^ 2 * K := by
    obtain ⟨B, var, cost⟩ := variation tile hd z hM he he' low i hi small d
    refine ⟨var.integrated.trans (ENNReal.ofReal_le_ofReal cost), ?_⟩
    apply (var.scaled_profile he (by positivity) (measurable_rotatedPhase hd _ d)
      (norm_rotatedPhase tile _ d)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost he.le)
      (by positivity : 0 ≤ 2 * (3 * M))).trans_eq
    change 2 * (3 * M) * (e * (A * M * K / e)) = _
    rw [mul_div_cancel₀ _ he.ne']
    ring
  constructor
  · apply (add_le_add (each .horizontal).1 (each .vertical).1).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · exact (add_le_add (each .horizontal).2 (each .vertical).2).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste
