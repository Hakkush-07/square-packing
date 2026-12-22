module

public import SquarePacking.WastedSpace.CompressionAngles.EndBound
public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the angle and the slope of the aligned cut -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- Bounds in the two natural units for the angle of the end columns.
The same data work for all four ends. -/
structure Tilt (q : ℝ) (W : ℕ) where
  c : ℝ
  s : ℝ
  p : ℝ
  d : ℝ
  α : ℝ
  large : 10000 ≤ q
  scale : (W : ℝ) = 4 * q ^ 4
  cos : Real.cos α = c
  sin : Real.sin α = -s
  cl : 8 / 9 < c
  cu : c < 1
  sp : 0 < s
  pl : 19 / 10 ≤ p * q ^ 2
  pu : p * q ^ 2 ≤ 3
  pc : p * c = s
  step : c + p * s = d
  cd : c * d = 1
  dl : 1 ≤ (1 - c) * q ^ 4
  du : (1 - c) * q ^ 4 ≤ 21 / 10
  slant : (s + (1 - c)) * q ^ 2 ≤ 6
  start : W + 1 - 17 / q ≤ (W + 9 : ℝ) * c + s
  stop : (W + 9 : ℝ) * c + s ≤ W + 1 - 13 / q

namespace Tilt

variable {q : ℝ} {W : ℕ}

theorem exists_tilt (hq : 10000 ≤ q) (hw : (W : ℝ) = 4 * q ^ 4) : Nonempty (Tilt q W) := by
  let z := (1 + 1 / q) / q ^ 2
  let c := (1 - z ^ 2) / (1 + z ^ 2)
  let s := 2 * z / (1 + z ^ 2)
  have qp : 0 < q := by linarith
  have qs : q ≤ q ^ 2 := by nlinarith
  have zr : z * q ^ 2 = 1 + 1 / q := div_mul_cancel₀ _ (by positivity)
  have zp : 0 < z := by unfold z; positivity
  have zu : z * q ^ 2 ≤ 101 / 100 := by
    linarith [(div_le_iff₀ qp).mpr (by linarith : (1 : ℝ) ≤ 1 / 100 * q)]
  have zl : 1 ≤ z * q ^ 2 := by linarith [show 0 ≤ 1 / q by positivity]
  have small : z ≤ 1 / 100 := by
    apply le_of_mul_le_mul_right _ (pow_pos qp 2)
    linarith
  obtain ⟨start, stop, cl, sp⟩ := column_height (by linarith : 64 ≤ q) qs
  rw [show 4 * (q ^ 2) ^ 2 = (W : ℝ) by rw [hw]; ring] at start stop
  change 8 / 9 < c at cl
  change 0 < s at sp
  have cp : 0 < c := by linarith
  have cu : c < 1 := by
    unfold c
    rw [div_lt_iff₀ (by positivity)]
    linarith [sq_pos_of_pos zp]
  have unit : c ^ 2 + s ^ 2 = 1 := by unfold c s; field_simp; ring
  have ca : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) cu.le
  have sa : Real.sin (Real.arccos c) = s := by
    have nn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
    apply (sq_eq_sq₀ nn sp.le).mp
    have sq := Real.cos_sq_add_sin_sq (Real.arccos c)
    rw [ca] at sq
    linarith
  have sl : 19 / 10 ≤ s * q ^ 2 := by
    unfold s
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [zl, pow_le_pow_left₀ zp.le small 2]
  have su : s * q ^ 2 ≤ 21 / 10 := by
    unfold s
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [zu, sq_nonneg z]
  refine ⟨⟨c, s, s / c, 1 / c, -Real.arccos c, hq, hw, by rw [Real.cos_neg, ca],
    by rw [Real.sin_neg, sa], cl, cu, sp, ?_, ?_, div_mul_cancel₀ _ cp.ne', ?_,
    mul_one_div_cancel cp.ne', ?_, ?_, ?_, start, stop⟩⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ cp]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ cp]; linarith
  · field_simp; linarith
  · unfold c
    rw [one_sub_div (by positivity : 1 + z ^ 2 ≠ 0), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) zl 2, pow_le_pow_left₀ zp.le small 2]
  · unfold c
    rw [one_sub_div (by positivity : 1 + z ^ 2 ≠ 0), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) zu 2, sq_nonneg z]
  · have ds : 1 - c ≤ s := by nlinarith [mul_pos cp (sub_pos.mpr cu)]
    linarith only [su, mul_le_mul_of_nonneg_right ds (sq_nonneg q)]

end Tilt

end SquarePacking.WastedSpace.CompressionAngles
