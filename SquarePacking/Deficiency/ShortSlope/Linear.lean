module

public import SquarePacking.WastedSpace.SharpWaste.TilePhaseTest
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading small displacements from the phase

Subtract the phase at the nominal height before projecting onto the
direction perpendicular to the mean. The error in the mean is then
multiplied by a small displacement. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open scoped ComplexConjugate

def project (c z : ℂ) : ℝ := (conj c * z).im / (2 * Real.pi)

theorem project_bound (c z : ℂ) : |project c z| ≤ ‖c‖ * ‖z‖ := by
  rw [project, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

theorem phase_distance (t r : ℝ) : ‖gridPhase (t + r) - gridPhase t‖ ≤ 8 * |r| := by
  apply (norm_gridPhase_sub_le ..).trans
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem linear_error (t : ℝ) {r B : ℝ} (hr : |r| ≤ B) (tiny : B ≤ 1 / 64) :
    |project (gridPhase t) (gridPhase (t + r) - gridPhase t) - r| ≤ 64 * B ^ 2 := by
  let x : ℂ := ↑(2 * Real.pi * r) * Complex.I
  have bd : ‖x‖ ≤ 8 * B := by
    unfold x
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul (by linarith [Real.pi_lt_four]) hr (abs_nonneg _) (by norm_num)
  have eq : project (gridPhase t) (gridPhase (t + r) - gridPhase t) - r =
      project 1 (Complex.exp x - 1 - x) := by
    unfold project
    rw [gridPhase_add, mul_sub, ← mul_assoc, Complex.conj_mul', norm_gridPhase]
    have e : gridPhase r = Complex.exp x := Circle.coe_exp _
    rw [e]
    simp only [Complex.ofReal_one, one_pow, one_mul, map_one, Complex.sub_im,
      show x.im = 2 * Real.pi * r by simp [x]]
    field_simp
  rw [eq]
  apply (project_bound ..).trans
  rw [norm_one, one_mul]
  apply (Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖x‖ ≤ 1)).trans
  exact (pow_le_pow_left₀ (norm_nonneg x) bd 2).trans_eq (by ring)

theorem projected_error {z c : ℂ} {B C r θ : ℝ} (t : ℝ)
    (tiny : B ≤ 1 / 64) (hr : |r| ≤ B) (hc : ‖c‖ ≤ 1)
    (near : ‖c - gridPhase t‖ ≤ C * B)
    (chord : ‖z - gridPhase (t + r)‖ ≤ 8 * θ) :
    |project c (z - gridPhase t) - r| ≤ 8 * θ + (8 * C + 64) * B ^ 2 := by
  let q := gridPhase t
  let p := gridPhase (t + r)
  have eq : project c (z - q) - r = project c (z - p) +
      (project (c - q) (p - q) + (project q (p - q) - r)) := by
    simp only [project, map_sub, mul_sub, sub_mul, Complex.sub_im]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  refine add_le_add ((project_bound ..).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hc).trans chord)) ?_
  apply (abs_add_le ..).trans
  have d : ‖p - q‖ ≤ 8 * B := (phase_distance t r).trans (by gcongr)
  have nn : 0 ≤ C * B := (norm_nonneg _).trans near
  exact (add_le_add ((project_bound ..).trans (mul_le_mul near d (norm_nonneg _) nn))
    (linear_error t hr tiny)).trans_eq (by ring)

end SquarePacking.Deficiency.ShortSlope
