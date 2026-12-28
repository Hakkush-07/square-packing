module

public import SquarePacking.WastedSpace.SharpWaste.ScaledTest
public import SquarePacking.WastedSpace.SharpWaste.RotatedProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative diagonal test in the mean-angle frame

At the physical radius 3M/e the coefficient of the two angular moments
is O(M²). The moments and both profile substitutions are paid for by
local waste alone. There is no flatness hypothesis in this estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

universe u

private theorem diagonalCost_bound :
    ∃ D > (0 : ℝ), ∀ {M e : ℝ}, 10 ≤ M → 0 < e → diagonalCost (3 * M / e) e ≤ D * M ^ 2 := by
  refine ⟨8 * Real.pi + 24 + 64 * (‖frequency 1‖ * 7) ^ 2, by positivity, ?_⟩
  intro M e hm he
  have hp : 0 < M := by linarith
  have w : weightBound (3 * M / e) e ≤ ‖frequency 1‖ * 7 * M := by
    rw [weightBound, mul_assoc (2 : ℝ), div_mul_cancel₀ _ he.ne', mul_assoc _ (7 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [diagonalCost, add_mul, mul_assoc (64 : ℝ), ← mul_pow]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weightBound_nonneg (by positivity) he.le)
      w 2) (by norm_num))

private theorem scaled_profile_cost {M e T : ℝ} (he : 0 < e)
    {x y : ℝ} (hx : x ≤ 2 * (3 * M / e) * (T / e))
    (hy : y ≤ 2 * (3 * M / e) * (T / e)) :
    2 * e ^ 2 * (x + y) ≤ 24 * M * T := by
  apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ 2 * e ^ 2)).trans_eq
  field_simp
  ring

/-- Appendix A, (A4), uniform over *all* bounded measurable mean-zero
tests on the two scaled intervals. The horizontal phase uses arguments
(q,p), so its profile is tested in q. The vertical profile is tested in p. -/
theorem diagonal_profile_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 →
      boxWaste tile z (100 * M / e) ≤ η →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let F := fun d => scaledPhase (rotatedPhase tile (profileFrame tile z M e) d) e
      ∀ a b, DiagonalTest (3 * M) 1 a → DiagonalTest (3 * M) 1 b →
        ‖profileTest a (F .vertical) (3 * M)‖ * ‖profileTest b (F .horizontal) (3 * M)‖ ≤
          C * M ^ 3 * boxWaste tile z (100 * M / e) := by
  obtain ⟨A, ε, hA, hε, moments⟩ := local_angle_estimate.{u}
  obtain ⟨B, τ, hB, hτ, variation⟩ := exists_profile_variation.{u}
  obtain ⟨D, hD, bound⟩ := diagonalCost_bound
  refine ⟨D * (A + 1) + 24 * B, min ε τ, by positivity, by positivity, ?_⟩
  intro ι tile hd z M e hM he he' low i hi small F a b ha hb
  let K := boxWaste tile z (100 * M / e)
  let R := 3 * M / e
  let r := 20 * M / e
  let frame := profileFrame tile z M e
  let H := rotatedPhase tile frame
  have hm : 0 < M := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hk : 0 ≤ K := boxWaste_nonneg ..
  have large : 200 ≤ r := (le_div_iff₀ he).mpr (by linarith)
  have rel : 20 * R = 3 * r := by unfold R r; ring
  have buf : 2 * R + 2 ≤ r := by linarith
  have sub : boxWaste tile z r ≤ K :=
    boxWaste_mono tile z (div_le_div_of_nonneg_right (by linarith) he.le)
  have m := (moments tile hd z hM he he' (low.trans (min_le_left ..)) i hi small).2
  have err (d) : (∫ p in box 0 R, profileError (H d) R p) ≤
      2 * R * (B * M * K / e) := by
    obtain ⟨v, h, cost⟩ := variation tile hd z hM he he' (low.trans (min_le_right ..)) i hi small d
    exact (h.integral_profile hr (measurable_rotatedPhase hd frame d)
      (norm_rotatedPhase tile frame d)).trans (mul_le_mul_of_nonneg_left cost (by positivity))
  have scaled := scaled_profile_cost he (err .horizontal) (err .vertical)
  have aa := ha.scale he (by positivity)
  have bb := hb.scale he (by positivity)
  have cost := packing_diagonal_residual hd frame hr.le buf he.le he' aa bb
  have diag := cost.trans (mul_le_mul_of_nonneg_left (add_le_add m sub) (diagonalCost_pos ..).le)
  have high := diag.trans (mul_le_mul_of_nonneg_right (bound hM he) (by positivity))
  unfold F
  rw [profileTest_scaled he (by positivity), profileTest_scaled he (by positivity)]
  apply (profile_product_le hr aa bb (measurable_rotatedPhase hd frame .horizontal)
    (measurable_rotatedPhase hd frame .vertical) (norm_rotatedPhase tile frame _)
    (norm_rotatedPhase tile frame _)).trans
  apply (add_le_add high scaled).trans
  have rest : 0 ≤ (D + 24 * B) * M ^ 2 * (M - 1) * K :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hk
  unfold K at rest
  linarith only [rest]

end SquarePacking.WastedSpace.SharpWaste
