module

public import SquarePacking.Piercing.Planar.Charge.Heron
public import SquarePacking.Piercing.Planar.Overlap
import SquarePacking.Piercing.Planar.Triangle.Eliminate.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating the two shorter sides

Separate the quadratic contribution to each overlap. The two remainders
pay for the square of the difference of the squared lengths, divided by
4c². Heron's identity then leaves just the area and longest side.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar

variable {a b c A : ℝ}

private def slack (t : ℝ) := (π * (g t - g 1) - (1 - t ^ 2)) / 2

private theorem slack_short (ha : 0 ≤ a) (ha' : a ≤ 1) :
    slack a = (1 - a) ^ 2 := by
  rw [slack, g_short ha ha', g_one]
  field_simp
  ring

private theorem slack_long (hb : 1 ≤ b) (hb' : b ≤ √2) :
    slack b = 2 * (√(b ^ 2 - 1) - arctan (√(b ^ 2 - 1))) := by
  rw [slack, g_long hb hb']
  ring

private theorem slack_nonneg (ha : 0 ≤ a) (ha' : a ≤ √2) : 0 ≤ slack a := by
  rcases le_total a 1 with h | h
  · rw [slack_short ha h]
    exact sq_nonneg _
  · rw [slack_long h ha']
    simpa using cubic_le_arctan h ha' (le_refl 0)

/-- For a long second side the deficit relative to the shorter side's
remainder is bounded by a cubic in the difference of the lengths. -/
private theorem long_gap (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1 ≤ b) (hb' : b ≤ √2) :
    ((b ^ 2 - a ^ 2) / (2 * b)) ^ 2 ≤ (1 - a) ^ 2 + slack b := by
  let d := (b ^ 2 - a ^ 2) / (2 * b)
  have hb₀ := zero_lt_one.trans_le hb
  have hab := ha'.trans hb
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)) (by positivity)
  change d ^ 2 ≤ _
  by_cases h : d ≤ 1 - a
  · exact (pow_le_pow_left₀ hd h 2).trans (le_add_of_nonneg_right (slack_nonneg hb₀.le hb'))
  have he : d - (1 - a) = b - 1 - (b - a) ^ 2 / (2 * b) := by
    unfold d
    field_simp
    ring
  have hsum : d + (1 - a) ≤ 2 * (b - a) := by
    linarith only [he, hb, div_nonneg (sq_nonneg (b - a)) (show 0 ≤ 2 * b by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr (le_of_not_ge h))
  have hmax := cubic_le_arctan hb hb' (sub_nonneg.mpr hab)
  rw [← he, ← slack_long hb hb'] at hmax
  linarith only [hmul, hmax]

private theorem slack_sum (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 0 < c) (hc' : c ≤ √2) :
    ((b ^ 2 - a ^ 2) / (2 * c)) ^ 2 ≤ slack a + slack b := by
  have hd := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2))
    (show 0 ≤ 2 * c by positivity)
  have hb' := hbc.trans hc'
  rcases le_total b 1 with hb | hb
  · have h : (b ^ 2 - a ^ 2) / (2 * c) ≤ b - a := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * c)).mpr
      linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2 * c - a - b by linarith)]
    rw [slack_short ha (hab.trans hb)]
    exact (pow_le_pow_left₀ hd (h.trans (sub_le_sub_right hb a)) 2).trans
      (le_add_of_nonneg_right (slack_nonneg (ha.trans hab) hb'))
  let x := min a 1
  have hx := le_min ha zero_le_one
  have hxa : x ≤ a := min_le_left _ _
  have h₁ : (1 - x) ^ 2 ≤ slack a := by
    rcases le_total a 1 with h | h
    · rw [slack_short ha h, show x = a from min_eq_left h]
    · rw [show x = 1 from min_eq_right h, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact slack_nonneg ha (hab.trans hb')
  have h₂ : (b ^ 2 - a ^ 2) / (2 * c) ≤ (b ^ 2 - x ^ 2) / (2 * b) := by
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2))
      (show 0 < 2 * b by linarith) (by linarith only [hbc] : 2 * b ≤ 2 * c)).trans ?_
    exact div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hx hxa 2) _)
      (by linarith)
  exact (pow_le_pow_left₀ hd h₂ 2).trans
    ((long_gap hx (min_le_right ..) hb hb').trans (add_le_add_left h₁ _))

/-- Lower bound for the two shorter overlaps in terms of c²−1 and A. -/
theorem eliminate_sides (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hc' : c ≤ √2) (hh : Heron a b c A) :
    π * (g a + g b - 2 * g 1) ≥ (3 - (c ^ 2 - 1)) / 2 - 8 * A ^ 2 / (1 + (c ^ 2 - 1)) := by
  have hc₀ := zero_lt_one.trans hc
  have h := slack_sum ha hab hbc hc₀ hc'
  have he : (3 - (c ^ 2 - 1)) / 2 - 8 * A ^ 2 / (1 + (c ^ 2 - 1)) =
      2 - a ^ 2 - b ^ 2 + 2 * ((b ^ 2 - a ^ 2) / (2 * c)) ^ 2 := by
    rw [add_sub_cancel]
    unfold Heron at hh
    field_simp
    linarith only [hh]
  rw [he]
  unfold slack at h
  linarith only [h]

end SquarePacking.Piercing.Planar
