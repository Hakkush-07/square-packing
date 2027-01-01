module

public import SquarePacking.Deficiency.Rectangle.Capture
public import SquarePacking.Deficiency.Rectangle.FieldProjection
public import SquarePacking.Deficiency.Rectangle.Primitive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Width-independent estimates at the deficiency scale

For height k and budget E = c k^(3/8), the extra cost E + √k is
o(E^(3/2)). This fits even the allowance for the wall potential.
The primitive error O(E^(3/2)) and the strip width R are both o(X).
-/

public section

open Filter Topology

namespace SquarePacking.Deficiency.Rectangle

private theorem decay {c p : ℝ} (pc : 0 < c) (hp : p < 0) :
    Tendsto (fun k : ℕ => (c * (k : ℝ) ^ (3 / 8 : ℝ)) ^ p) atTop (𝓝 0) := by
  have grow : Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop pc
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp grow

/-- Smaller than the E^(3/2) allowance in the wall potential, before
averaging or multiplying by the reciprocal cutoff. -/
theorem height_error {c : ℝ} (pc : 0 < c) :
    Tendsto (fun k : ℕ =>
      let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
      (E + Real.sqrt k) / (E * Real.sqrt E)) atTop (𝓝 0) := by
  have lim := (decay pc (by norm_num : (-1 / 2 : ℝ) < 0)).add
    ((decay pc (by norm_num : (-1 / 6 : ℝ) < 0)).const_mul (c ^ (-(4 / 3) : ℝ)))
  rw [mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
  have pe : 0 < E := by unfold E; positivity
  have height : Real.sqrt k = c ^ (-(4 / 3) : ℝ) * E ^ (4 / 3 : ℝ) := by
    unfold E
    rw [Real.mul_rpow pc.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← mul_assoc, ← Real.rpow_add pc, neg_add_cancel, Real.rpow_zero, one_mul,
      show (3 / 8 : ℝ) * (4 / 3) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  change E ^ (-1 / 2 : ℝ) + c ^ (-(4 / 3) : ℝ) * E ^ (-1 / 6 : ℝ) =
    (E + Real.sqrt k) / (E * Real.sqrt E)
  rw [height, Real.sqrt_eq_rpow, add_div, mul_div_assoc (c ^ (-(4 / 3) : ℝ)),
    show E * E ^ (1 / 2 : ℝ) = E ^ (3 / 2 : ℝ) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add pe, Real.rpow_one],
    ← Real.rpow_sub pe, show (4 / 3 : ℝ) - 3 / 2 = -1 / 6 by norm_num,
    show E / E ^ (3 / 2 : ℝ) = E ^ (-1 / 2 : ℝ) by
      rw [show (-1 / 2 : ℝ) = 1 - 3 / 2 by norm_num, Real.rpow_sub pe, Real.rpow_one]]

/-- Exact conversions for the main energy, strip area and width. -/
theorem energy_units {E : ℝ} (pe : 0 < E) :
    let e := E ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let X := E / d
    let R := E / e
    X = E ^ (5 / 3 : ℝ) ∧ E ^ 2 * e = X ∧ d ^ 2 * R = 1 ∧ R / X = e := by
  intro e d X R
  have ep : 0 < e := Real.rpow_pos_of_pos pe _
  have cube : e ^ 3 = E⁻¹ := by
    unfold e
    rw [← Real.rpow_mul_natCast pe.le, show (-1 / 3 : ℝ) * ↑(3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have rel : E ^ 2 * e = X := by
    change E ^ 2 * e = E / e ^ 2
    field_simp
    rw [cube]
    field_simp
  refine ⟨?_, rel, ?_, ?_⟩
  · rw [← rel, ← Real.rpow_two, ← Real.rpow_add pe, show (2 : ℝ) + -1 / 3 = 5 / 3 by norm_num]
  · change (e ^ 2) ^ 2 * (E / e) = 1
    field_simp
    rw [cube]
    field_simp
  change (E / e) / (E / e ^ 2) = e
  field_simp

/-- The three errors in the capped energy, exceptional widths and
vertical primitives, with any fixed multipliers. -/
theorem error_limit {c : ℝ} (pc : 0 < c) (A B C : ℝ) :
    Tendsto (fun k : ℕ =>
      let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let R := E / e
      let X := E / e ^ 2
      (A * (E + Real.sqrt k) + B * R + C * (E * Real.sqrt E)) / X) atTop (𝓝 0) := by
  have small := decay pc (by norm_num : (-1 / 6 : ℝ) < 0)
  have strip := decay pc (by norm_num : (-1 / 3 : ℝ) < 0)
  have lim := ((((height_error pc).mul small).const_mul A).add
    (strip.const_mul B)).add (small.const_mul C)
  simp only [mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
  let e := E ^ (-1 / 3 : ℝ)
  let X := E / e ^ 2
  have pe : 0 < E := by unfold E; positivity
  obtain ⟨eq, _, _, width⟩ := energy_units pe
  have phase : E ^ (-1 / 6 : ℝ) = E * Real.sqrt E / X := by
    change X = _ at eq
    rw [eq, Real.sqrt_eq_rpow, show (-1 / 6 : ℝ) = (1 + 1 / 2) - 5 / 3 by norm_num,
      Real.rpow_sub pe, Real.rpow_add pe, Real.rpow_one]
  change (E / e) / X = e at width
  change A * ((E + Real.sqrt k) / (E * Real.sqrt E) * E ^ (-1 / 6 : ℝ)) +
    B * e + C * E ^ (-1 / 6 : ℝ) =
      (A * (E + Real.sqrt k) + B * (E / e) + C * (E * Real.sqrt E)) / X
  rw [phase, div_mul_div_cancel₀ (by positivity : E * Real.sqrt E ≠ 0)]
  conv_lhs => rw [← width]
  ring

/-- The normalized bound in `vertical_energy`. The two adjustable terms
are the small-angle cutoff and the exceptional area of the middle band. -/
theorem vertical_energy_limit {c : ℝ} (pc : 0 < c) (A α K C κ : ℝ) :
    Tendsto (fun k : ℕ =>
      let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let d := e ^ 2
      let R := E / e
      let X := E / d
      (A * (E ^ 2 * (Real.sqrt (3 * α) * e) + E + Real.sqrt k) +
        (K * d) ^ 2 * (C * κ * R * X)) / X)
      atTop (𝓝 (A * Real.sqrt (3 * α) + K ^ 2 * C * κ)) := by
  have lim := (error_limit pc A 0 0).const_add (A * Real.sqrt (3 * α) + K ^ 2 * C * κ)
  simp only [zero_mul, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
  let e := E ^ (-1 / 3 : ℝ)
  let d := e ^ 2
  let R := E / e
  let X := E / d
  have pe : 0 < E := by unfold E; positivity
  have px : 0 < X := by unfold X d e; positivity
  obtain ⟨_, main, area, _⟩ := energy_units pe
  change E ^ 2 * e = X at main
  change d ^ 2 * R = 1 at area
  change A * Real.sqrt (3 * α) + K ^ 2 * C * κ + A * (E + Real.sqrt k) / X =
    (A * (E ^ 2 * (Real.sqrt (3 * α) * e) + E + Real.sqrt k) +
      (K * d) ^ 2 * (C * κ * R * X)) / X
  rw [add_div' _ _ _ px.ne']
  congr 1
  linear_combination -A * Real.sqrt (3 * α) * main - K ^ 2 * C * κ * X * area

end SquarePacking.Deficiency.Rectangle
