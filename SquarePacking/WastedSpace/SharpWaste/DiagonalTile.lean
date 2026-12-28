module

public import SquarePacking.WastedSpace.SharpWaste.ParallelTile
public import SquarePacking.Fourier.TileFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diagonal cancellation on a single rotated tile

Freeze the test at the center. The constant part has two vanishing
Fourier factors at angle zero. On the remainder use the small change
of domain. Thus an arbitrary slowly varying weight works, including a
product of two Lipschitz cutoffs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

/-- Each factor at diagonal frequency vanishes at the upright orientation.
The angle is the actual deviation in the chosen frame. -/
theorem diagonal_tile_le (q : UnitSquare) :
    ‖∫ p in q.openTile, planeMode 1 1 p‖ ≤ 64 * q.angle ^ 2 := by
  by_cases small : |q.angle| ≤ 1 / 8
  · obtain ⟨_, _, a, b, _⟩ := rotated_modeMean_product (m := 1) (n := 1) (M := 1)
      one_ne_zero one_ne_zero (by norm_num) (by norm_num) (θ := q.angle) (by simpa using small)
    norm_num at a b
    have eq : (∫ p in q.openTile, planeMode 1 1 p) =
        planeMode 1 1 q.center * (modeMean (rotatedFrequency 1 1 q.angle) *
          modeMean (rotatedFrequency 1 1 (-q.angle))) := by
      rw [integral_openTile_frame q (continuous_planeMode ..)]
      simp only [planeMode_frame]
      simp only [squareAverage, modeMean, unitAverage,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    rw [eq, norm_mul, norm_planeMode, one_mul, norm_mul]
    apply (mul_le_mul a b (norm_nonneg _) (by positivity)).trans
    nlinarith [sq_abs q.angle, sq_nonneg q.angle]
  · apply (norm_setIntegral_le_of_norm_le_const (by simp : volume q.openTile < ⊤)
      (fun p _ => (norm_planeMode 1 1 p).le)).trans
    simp only [measureReal_def, UnitSquare.volume_openTile, ENNReal.toReal_one, mul_one]
    nlinarith [sq_abs q.angle]

theorem parallelBox_eq (q : UnitSquare) :
    parallelBox q = (⟨q.center, 0⟩ : UnitSquare).closedTile := by
  ext p
  simp only [parallelBox, mem_box_iff, abs_le, UnitSquare.closedTile, mem_preimage,
    mem_prod, mem_Icc, UnitSquare.coord, Real.cos_zero, Real.sin_zero, mul_zero, mul_one,
    add_zero, zero_add]

theorem diagonal_parallelBox (q : UnitSquare) :
    (∫ p in parallelBox q, planeMode 1 1 p) = 0 := by
  rw [parallelBox_eq, setIntegral_congr_set (UnitSquare.closedTile_ae_eq_openTile _)]
  exact norm_le_zero_iff.mp ((diagonal_tile_le ⟨q.center, 0⟩).trans (by norm_num))

/-- The diagonal comparison for Appendix A3. The variation of the test
on the unit neighborhood can be of order e. There is no e² error per tile. -/
theorem diagonal_tile_comparison (q : UnitSquare) {ψ : Point → ℂ} {D : ℝ}
    (hψ : Continuous ψ) (hd : 0 ≤ D)
    (osc : ∀ p ∈ box q.center 1, ‖ψ p - ψ q.center‖ ≤ D) :
    ‖(∫ p in q.openTile, ψ p * planeMode 1 1 p) -
      ∫ p in parallelBox q, ψ p * planeMode 1 1 p‖ ≤
      6 * D * |q.angle| + 64 * ‖ψ q.center‖ * q.angle ^ 2 := by
  let f := fun p => (ψ p - ψ q.center) * planeMode 1 1 p
  have cf : Continuous f := (hψ.sub continuous_const).mul (continuous_planeMode ..)
  have cmp := integral_parallelBox_le q (f := f)
    (cf.continuousOn.integrableOn_compact (compact_box _ _)) hd
    (fun p hp => by unfold f; rw [norm_mul, norm_planeMode, mul_one]; exact osc p hp)
  have split (S : Set Point) (comp : IsCompact S) :
      (∫ p in S, f p) = (∫ p in S, ψ p * planeMode 1 1 p) -
        ψ q.center * ∫ p in S, planeMode 1 1 p := by
    simp only [f, sub_mul]
    rw [integral_sub (f := fun p => ψ p * planeMode 1 1 p)
      (g := fun p => ψ q.center * planeMode 1 1 p)
      ((hψ.mul (continuous_planeMode ..)).continuousOn.integrableOn_compact comp)
      ((continuous_const.mul (continuous_planeMode ..)).continuousOn.integrableOn_compact comp),
      integral_const_mul]
  rw [← setIntegral_congr_set q.closedTile_ae_eq_openTile, split _ q.isCompact_closedTile,
    setIntegral_congr_set q.closedTile_ae_eq_openTile,
    setIntegral_congr_set q.closedTile_ae_eq_openTile, split (parallelBox q) (compact_box _ _),
    diagonal_parallelBox, mul_zero, sub_zero, sub_right_comm] at cmp
  have c := mul_le_mul_of_nonneg_left (diagonal_tile_le q) (norm_nonneg (ψ q.center))
  rw [← norm_mul, ← mul_assoc, mul_comm _ (64 : ℝ)] at c
  exact (norm_le_norm_sub_add _ _).trans (add_le_add cmp c)

end SquarePacking.WastedSpace.SharpWaste
