module

public import SquarePacking.Finite.Narrow.Variation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Geometry of the two alternating contacts -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real Finite.SevenDeletions.Projection

def hyp (x : ℝ) := √(1 + x ^ 2)
def width (x : ℝ) := (1 + x) / hyp x
def tilt (x : ℝ) := -arctan x

/-- Half of each of the two vertical increments in the interior. -/
def riseA (W x : ℝ) := (hyp x - x * (W - width x)) / 2
def riseB (W x : ℝ) := (hyp x - (W - width x)) / (2 * x)

theorem hyp_sq (x : ℝ) : hyp x ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)

theorem hyp_pos (x : ℝ) : 0 < hyp x := by unfold hyp; positivity

theorem width_bounds {x : ℝ} (p : 0 < x) : 1 ≤ width x ∧ width x ≤ √2 := by
  have h := hyp_pos x
  unfold width
  constructor
  · rw [le_div_iff₀ h]
    nlinarith [hyp_sq x]
  · rw [div_le_iff₀ h]
    have e : (√2 * hyp x) ^ 2 = 2 * (1 + x ^ 2) := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hyp_sq]
    nlinarith only [e, sq_nonneg (1 - x), mul_pos (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) h]

theorem step_root {x : ℝ} (p : 0 < x) :
    √(span x ^ 2 + 2 * span x) = hyp x * (1 + 1 / x) := by
  have r := hyp_pos x
  rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  unfold span
  field_simp
  linear_combination (x + 1) ^ 2 * hyp_sq x

theorem rises {x : ℝ} (W : ℝ) (p : 0 < x) :
    step W x = riseA W x + riseB W x := by
  have r := hyp_pos x
  rw [step, step_root p]
  unfold span riseA riseB width
  field_simp
  ring_nf
  linarith only [hyp_sq x, congrArg (fun u : ℝ => x * u) (hyp_sq x)]

theorem clearances {W x : ℝ} (p : 0 < x) (q : x ≤ 1) (hi : W ≤ 2) :
    width x / 2 ≤ 2 * riseA W x ∧ width x / 2 ≤ 2 * riseB W x := by
  have h := hyp_pos x
  have r := hyp_sq x
  have c : hyp x ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_nonneg (x ^ 2)]
  have t := mul_le_mul_of_nonneg_right hi (mul_pos p h).le
  have u := mul_le_mul_of_nonneg_right c p.le
  have v := mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 1 - 2 * x + 2 * x ^ 2 by
    nlinarith [sq_nonneg (1 - x)])
  unfold riseA riseB width
  constructor
  · field_simp
    linarith only [r, t, u, v]
  · field_simp
    linarith only [r, mul_le_mul_of_nonneg_right hi h.le, c, mul_le_mul_of_nonneg_left q p.le]

theorem width_normal (x : ℝ) (p : 0 < x) :
    radius (tilt x) (1, 0) = width x / 2 ∧ radius (tilt x) (0, 1) = width x / 2 := by
  have h := hyp_pos x
  have u : cos (tilt x) = 1 / hyp x := by rw [tilt, cos_neg, cos_arctan]; rfl
  have v : sin (tilt x) = -(x / hyp x) := by rw [tilt, sin_neg, sin_arctan]; rfl
  simp only [radius, u, v, mul_one, mul_zero, zero_sub, add_zero, sub_zero,
    zero_add, abs_neg, abs_of_pos (one_div_pos.mpr h), abs_of_pos (div_pos p h), width]
  constructor <;> ring

theorem contact_normal (x : ℝ) :
    radius (tilt x) (x, 1) = hyp x / 2 ∧ radius (tilt x) (-1, x) = hyp x / 2 := by
  have h := hyp_pos x
  have u : cos (tilt x) = 1 / hyp x := by rw [tilt, cos_neg, cos_arctan]; rfl
  have v : sin (tilt x) = -(x / hyp x) := by rw [tilt, sin_neg, sin_arctan]; rfl
  have e : 1 / hyp x * 1 - -(x / hyp x) * x = hyp x := by
    field_simp
    linarith [hyp_sq x]
  have f : 1 / hyp x * x + -(x / hyp x) * 1 = 0 := by ring
  have g : 1 / hyp x * (-1) + -(x / hyp x) * x = -hyp x := by linarith
  have i : 1 / hyp x * x - -(x / hyp x) * (-1) = 0 := by ring
  simp only [radius, u, v, e, f, g, i, abs_neg, abs_of_pos h, abs_zero, zero_add, add_zero,
    and_self]

theorem wide {k : ℕ} {x W : ℝ} (p : 0 < x) (q : x ≤ 1) (hi : W ≤ 2)
    (short : height k W x < k + 2) : √2 ≤ W := by
  by_contra! bad
  have pos : 0 ≤ alpha W := by unfold alpha; linarith
  have h : 1 ≤ step W x := by
    have r : 1 < √2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
    linarith [step_bound hi p q, mul_nonneg pos (sq_nonneg (1 - x))]
  unfold height at short
  linarith [mul_nonneg pos p.le, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

end SquarePacking.Narrow
