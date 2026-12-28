module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalTile
public import SquarePacking.WastedSpace.SharpWaste.Gap.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal moment of boxes, whole low tiles and holes
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

/-- Work in the frame of the high squares. -/
def moment (Q : Set Point) := frequency 1 ^ 2 * ∫ z in Q, planeMode 1 1 z

theorem moment_box {a b j k : ℝ} (ab : a ≤ b) (jk : j ≤ k) :
    moment (Icc a b ×ˢ Icc j k) =
      (gridPhase b - gridPhase a) * (gridPhase k - gridPhase j) := by
  have nz : frequency 1 ≠ 0 := by
    simp [frequency,Real.pi_pos.ne']
  have split : planeMode 1 1 = fun z => mode 1 z.1 * mode 1 z.2 := by
    ext z
    simp only [planeMode,Int.cast_one,mul_comm]
  rw [moment,split,Measure.volume_eq_prod,setIntegral_prod_mul,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ab, ← intervalIntegral.integral_of_le jk,
    integral_mode_eq one_ne_zero,integral_mode_eq one_ne_zero]
  simp only [mode,one_mul]
  field_simp

/-- A full high tile and a high tile cut on just one side have at
least one uncut chord. -/
theorem moment_chord {a b j k : ℝ} (ab : a ≤ b) (jk : j ≤ k)
    (full : b = a + 1 ∨ k = j + 1) :
    moment (Icc a b ×ˢ Icc j k) = 0 := by
  have per (s : ℝ) : gridPhase (s + 1) = gridPhase s := by
    rw [gridPhase_add,show gridPhase 1 = 1 by simpa using gridPhase_intCast 1,mul_one]
  rw [moment_box ab jk]
  rcases full with rfl | rfl <;> simp [per]

private theorem norm_factor : ‖frequency 1 ^ 2‖ = (2 * Real.pi) ^ 2 := by
  rw [norm_pow,frequency,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    mul_one,abs_of_pos (by positivity)]

theorem moment_waste {U : Set Point} (fin : volume U ≠ ⊤) :
    ‖moment U‖ ≤ (2 * Real.pi) ^ 2 * (volume U).toReal := by
  rw [moment,norm_mul,norm_factor]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [measureReal_def] using norm_setIntegral_le_of_norm_le_const
    (f := planeMode 1 1) (C := 1) (lt_top_iff_ne_top.mpr fin)
    (fun p _ => (norm_planeMode 1 1 p).le)

/-- The cost is quadratic in the angular error relative to the common
high frame. Both Fourier factors are needed here. -/
theorem moment_low {ι : Type*} (S : Finset ι) (q : ι → UnitSquare) {t : ℝ}
    (low : ∀ i ∈ S, |(q i).angle| ≤ t) :
    ‖∑ i ∈ S, moment (q i).openTile‖ ≤
      (2 * Real.pi) ^ 2 * (64 * t ^ 2 * S.card) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (2 * Real.pi) ^ 2 * (64 * t ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [moment,norm_mul,norm_factor]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (diagonal_tile_le _).trans
      have a := low i hi
      nlinarith [sq_abs (q i).angle,abs_nonneg (q i).angle]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end SquarePacking.WastedSpace.SharpWaste.Gap
