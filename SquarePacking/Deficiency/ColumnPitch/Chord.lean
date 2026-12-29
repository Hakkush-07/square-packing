module

public import SquarePacking.Deficiency.ColumnPitch.Intervals
public import SquarePacking.Deficiency.StripCover.Layout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unit intervals inside the vertical chords

The central half of the column crosses each square from bottom to top.
Removing the ends of the chord costs at most the squared inclination. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

def start (q : UnitSquare) (x : ℝ) :=
  q.center.2 + (x - q.center.1) * slope q - 1 / 2

variable {q : UnitSquare} {x y : ℝ}

theorem cos_loss (q : UnitSquare) : 1 - Real.cos q.signedAngle ≤ q.inclination ^ 2 / 2 := by
  rw [← q.abs_signedAngle, sq_abs]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := q.signedAngle)]

theorem sin_le (q : UnitSquare) : |Real.sin q.signedAngle| ≤ q.inclination :=
  Real.abs_sin_le_abs.trans_eq q.abs_signedAngle

theorem cos_lower (small : q.inclination ≤ 1 / 16) : 1 / 2 ≤ Real.cos q.signedAngle := by
  linarith only [cos_loss q, pow_le_pow_left₀ q.inclination_nonneg small 2]

theorem slope_cos (small : q.inclination ≤ 1 / 16) :
    slope q * Real.cos q.signedAngle = Real.sin q.signedAngle := by
  rw [StripCover.slope, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (by linarith [cos_lower small])]

theorem slope_bound (small : q.inclination ≤ 1 / 16) : |slope q| ≤ 2 * q.inclination := by
  have b := sin_le q
  rw [← slope_cos small, abs_mul, abs_of_pos (by linarith [cos_lower small] :
    0 < Real.cos q.signedAngle)] at b
  linarith only [b, mul_le_mul_of_nonneg_left (cos_lower small) (abs_nonneg (slope q))]

theorem slope_error (small : q.inclination ≤ 1 / 16) :
    |slope q - Real.sin q.signedAngle| ≤ q.inclination ^ 2 := by
  have h : |slope q| ≤ 1 := by linarith [slope_bound small]
  rw [← slope_cos small, ← mul_one_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) h).trans
    (by linarith [cos_loss q, sq_nonneg q.inclination])

theorem start_shift (small : q.inclination ≤ 1 / 16) (core : |x - q.center.1| ≤ 3 / 8) :
    |start q x - (q.center.2 - 1 / 2)| ≤ q.inclination := by
  rw [start, sub_sub_sub_cancel_right, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul core (slope_bound small) (abs_nonneg _) (by norm_num)).trans
    (by linarith [q.inclination_nonneg])

private theorem vertical (small : q.inclination ≤ 1 / 16) (x y : ℝ) :
    (q.canonical.coord (x, y)).2 = (y - (start q x + 1 / 2)) * Real.cos q.signedAngle := by
  simp only [UnitSquare.coord, UnitSquare.canonical, start]
  linarith only [congrArg ((x - q.center.1) * ·) (slope_cos small)]

theorem core_inside (small : q.inclination ≤ 1 / 16) (core : |x - q.center.1| ≤ 3 / 8)
    (hy : y ∈ unit (start q x)) : (x, y) ∈ q.openTile := by
  rw [← q.openTile_canonical]
  change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
  obtain ⟨bot, top⟩ := hy
  constructor
  · have h : |y - q.center.2| ≤ 1 := by
      obtain ⟨a, b⟩ := abs_le.mp (start_shift small core)
      rw [abs_le]; constructor <;> linarith
    apply abs_lt.mp
    simp only [UnitSquare.coord, UnitSquare.canonical]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul core (Real.abs_cos_le_one q.signedAngle) (abs_nonneg _)
      (by norm_num), mul_le_mul h ((sin_le q).trans small) (abs_nonneg _) zero_le_one]
  · apply abs_lt.mp
    rw [vertical small, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt
      (abs_lt.mpr ⟨by linarith, by linarith⟩)

def outer (q : UnitSquare) (x : ℝ) :=
  Ioo (start q x - q.inclination ^ 2 / 2) (start q x + 1 + q.inclination ^ 2 / 2)

theorem chord_outer (small : q.inclination ≤ 1 / 16) (hy : (x, y) ∈ q.openTile) :
    y ∈ outer q x := by
  rw [← q.openTile_canonical] at hy
  have h := abs_lt.mpr hy.2
  rw [vertical small, abs_mul, abs_of_pos (by linarith [cos_lower small] :
    0 < Real.cos q.signedAngle)] at h
  have b : |y - (start q x + 1 / 2)| < 1 / 2 + q.inclination ^ 2 / 2 := by
    rw [← mul_lt_mul_iff_left₀ (show 0 < Real.cos q.signedAngle by linarith [cos_lower small])]
    linarith only [h, cos_loss q,
      mul_le_mul_of_nonneg_left (cos_lower small) (sq_nonneg q.inclination)]
  obtain ⟨left, right⟩ := abs_lt.mp b
  exact ⟨by linarith, by linarith⟩

theorem ends_length (q : UnitSquare) (x : ℝ) :
    volume.real (outer q x \ unit (start q x)) = q.inclination ^ 2 := by
  have nn := sq_nonneg q.inclination
  have sub : unit (start q x) ⊆ outer q x :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  rw [measureReal_sdiff sub measurableSet_Ioo measure_Ioo_lt_top.ne, outer, unit,
    Real.volume_real_Ioo, Real.volume_real_Ioo, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

end SquarePacking.Deficiency.ColumnPitch
