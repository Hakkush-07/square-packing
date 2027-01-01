module

public import SquarePacking.Deficiency.Rectangle.Blocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tall-strip scale

First let the waste budget E grow on its own. The rounded height is
asymptotic to E^(7/6). All tests for selecting columns, and both error
budgets, are functions of E and fixed constants alone. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Filter Topology

namespace Tall

def height (E : ℝ) : ℕ := ⌈E ^ (7 / 6 : ℝ)⌉₊

def rate (E : ℝ) := 1 / E ^ (5 / 3 : ℝ)

def size (C M E : ℝ) := C * (height E * (M * rate E))

def travel (C G M E : ℝ) := G * (E + size C M E)

def relative (C G M E : ℝ) :=
  relativeBudget (height E) (M * rate E) (travel C G M E) (G * size C M E)

def trimming (C G M E : ℝ) :=
  trimBudget (height E) (size C M E) (M * rate E) (G * size C M E)

theorem height_growth : Tendsto (fun E => (height E : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 6)))

theorem rounded : Tendsto (fun E : ℝ => (height E : ℝ) / E ^ (7 / 6 : ℝ)) atTop (𝓝 1) :=
  tendsto_nat_ceil_div_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 6))

private theorem decay {p : ℝ} (hp : p < 0) :
    Tendsto (fun E : ℝ => E ^ p) atTop (𝓝 0) := by
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp)

theorem motion_limit : Tendsto (fun E : ℝ => E / height E) atTop (𝓝 0) := by
  have lim := (decay (by norm_num : (-1 / 6 : ℝ) < 0)).div rounded one_ne_zero
  rw [zero_div] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E pe
  simp only [Pi.div_apply]
  rw [show (-1 / 6 : ℝ) = 1 - 7 / 6 by norm_num, Real.rpow_sub pe, Real.rpow_one,
    div_div_div_cancel_right₀ (by positivity)]

theorem rate_limit : Tendsto rate atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3))

theorem anchor_limit : Tendsto (fun E => E * rate E) atTop (𝓝 0) := by
  refine (decay (by norm_num : (-2 / 3 : ℝ) < 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E pe
  rw [show (-2 / 3 : ℝ) = 1 - 5 / 3 by norm_num, Real.rpow_sub pe, Real.rpow_one,
    rate, mul_one_div]

theorem height_rate : Tendsto (fun E => (height E : ℝ) * rate E) atTop (𝓝 0) := by
  have lim := rounded.mul (decay (by norm_num : (-1 / 2 : ℝ) < 0))
  rw [mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E pe
  rw [show (-1 / 2 : ℝ) = 7 / 6 - 5 / 3 by norm_num, Real.rpow_sub pe,
    div_mul_div_cancel₀ (by positivity), rate, mul_one_div]

variable (C G M : ℝ)

theorem size_limit : Tendsto (size C M) atTop (𝓝 0) := by
  have lim := height_rate.const_mul (C * M)
  rw [mul_zero] at lim
  exact lim.congr fun E => by unfold size; ring

theorem travel_limit :
    Tendsto (fun E => travel C G M E / height E) atTop (𝓝 0) := by
  have lim := (motion_limit.add ((size_limit C M).div_atTop height_growth)).const_mul G
  rw [add_zero, mul_zero] at lim
  exact lim.congr fun E => by unfold travel; ring

theorem face_limit :
    Tendsto (fun E =>
      faceBudget (size C M E) (M * rate E) (travel C G M E) (G * size C M E) / height E)
      atTop (𝓝 0) := by
  have z := size_limit C M
  have lim := ((rate_limit.const_mul M).div_atTop height_growth).add
    ((((z.div_atTop height_growth).const_mul (5 * G)).add
      ((z.mul (travel_limit C G M)).const_mul 33)).const_mul 2)
  simp only [mul_zero, add_zero] at lim
  exact lim.congr fun E => by unfold faceBudget pitchBudget; ring

theorem relative_limit : Tendsto (relative C G M) atTop (𝓝 0) := by
  have z := (size_limit C M).const_mul G
  have lim := (((rate_limit.const_mul M).add (z.const_mul 2)).const_mul 4).add
    ((z.const_mul 4).add ((travel_limit C G M).const_mul 2))
  have scaled := lim.const_mul 16
  simp only [mul_zero, add_zero] at scaled
  exact scaled

/-- The error in the price is little-o of the inverse of X, even
though the square of the strip allowance is larger than that scale. -/
theorem trimming_limit :
    Tendsto (fun E => trimming C G M E / rate E) atTop (𝓝 0) := by
  have lim := (((rate_limit.const_mul M).const_mul 12).add
    (((size_limit C M).const_mul G).const_mul 84)).const_mul (112 * (C * M))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), height_growth.eventually
    (eventually_gt_atTop 0)] with E pe ph
  have p : 0 < rate E := by unfold rate; positivity
  have eq : size C M E / height E = C * M * rate E := by unfold size; field_simp
  rw [trimming, trimBudget, eq]
  field_simp

theorem ready (pm : 0 < M) :
    ∀ᶠ E in atTop, Ready C E (height E) (size C M E) (M * rate E) (travel C G M E)
      (G * size C M E) := by
  have z := size_limit C M
  have tiny := ((rate_limit.const_mul M).add ((((z.const_mul G).add
    ((z.pow 2).const_mul 90))).const_mul 2)).const_mul 42
  have room := ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop height_growth).add
    (((travel_limit C G M).const_mul 2).add ((face_limit C G M).const_mul 6))
  have motion := motion_limit.const_mul C
  have start := anchor_limit.const_mul (16 * M * C)
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at tiny room motion start
  filter_upwards [eventually_gt_atTop (0 : ℝ), height_growth.eventually (eventually_ge_atTop 4),
    z.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48)),
    start.eventually (gt_mem_nhds zero_lt_one), motion.eventually (gt_mem_nhds zero_lt_one),
    tiny.eventually (gt_mem_nhds zero_lt_one),
    room.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))]
    with E pe ph scale init move small gap
  have hp : 0 < (height E : ℝ) := by linarith
  refine ⟨ph, by unfold rate; positivity, by linarith only [scale], by linarith only [init],
    ?_, small.le, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hp, one_mul] at move
    exact move.le
  rw [← div_le_iff₀ hp]
  exact le_trans (le_of_eq (by ring)) gap.le

end Tall

end SquarePacking.Deficiency.Rectangle
