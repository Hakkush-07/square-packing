module

public import SquarePacking.Piercing.Planar.Triangle.Short
public import SquarePacking.Piercing.Planar.Triangle.LargeGap
public import SquarePacking.Piercing.Planar.Triangle.Small
public import SquarePacking.Piercing.Planar.Triangle.Truncate
public import SquarePacking.Piercing.Planar.Triangle.UpperTable
public import SquarePacking.Piercing.Planar.Triangle.LowerTable

/-! # The sharp triangle inequality for planar piercing

The score is area plus the orientation-averaged overlap contribution
and the three signed charges. A short face achieves the minimum only at
the unit equilateral triangle. All faces with a long side have a strict gap.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real
namespace Face

variable (T : Face)

private theorem double_charge (hc : 1 < T.c) (lo : E (T.c ^ 2 - 1) ≤ T.A)
    (hi : T.A ≤ 0.39) : 0.593 < T.A + T.S := by
  obtain ⟨hx, hx'⟩ := T.long_parameter hc
  rcases le_total 0.25 (T.c ^ 2 - 1) with h | h
  · exact (lower_double_right h hx' lo hi).trans_le (T.branches hc).1
  rcases le_total T.A (0.29 + 0.30 * (T.c ^ 2 - 1)) with hA | hA
  · exact (lower_double_left hx h lo hA).trans_le (T.branches hc).1
  have acute : T.c ^ 2 < T.a ^ 2 + T.b ^ 2 := by
    linarith only [hA, hx, T.heron.area_le T.nonneg (T.nonneg.trans T.ab),
      sq_nonneg (T.a - T.b)]
  have test : T.c * (1 + √(T.c ^ 2 - 1) / 2) ≤ 4 * T.A := by
    let x := T.c ^ 2 - 1
    have z : √x ≤ 0.5 := sqrt_le_iff.mpr ⟨by norm_num, by unfold x; linarith only [h]⟩
    have c : T.c ≤ 1 + x / 2 := by unfold x; linarith only [sq_nonneg (T.c - 1)]
    apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + √x / 2)).trans
    change 0.29 + 0.30 * x ≤ T.A at hA
    linarith only [hA, mul_le_mul_of_nonneg_left z (show 0 ≤ x from hx),
      sq_sqrt (show 0 ≤ x from hx), sq_nonneg (√x - 10 / 23)]
  linarith only [acute_mean_ge T acute hc T.c_le test, hi]

private theorem target_lt : 1 - √3 / 4 < 0.567 := by
  have h : 1.732 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [h]

private theorem middle_score (hc : 1 < T.c) (lo : D (T.c ^ 2 - 1) ≤ T.A)
    (hi : T.A ≤ H (T.c ^ 2 - 1)) (hA : 0.39 ≤ T.A) : 1 - √3 / 4 < T.score := by
  let x := T.c ^ 2 - 1
  obtain ⟨hx, hx'⟩ := T.long_parameter hc
  have hd : 0 ≤ D x := by unfold D; positivity
  obtain ⟨d, m, p, last⟩ := Table.all hx hx'
  have useR : upperBranch x T.A ≤ T.A + T.S := (T.branches hc).2
  rw [score, correction]
  rcases le_total T.A (nonnegThreshold x) with h | h
  · have good := upper_between hx hd d m lo h
    have charge := charge_sum_lower_bound_of_area T.nonneg T.ab T.bc T.pos T.heron hA
    linarith only [target_lt, good, useR, charge]
  have charge := triangleCharge_nonneg_of_area T.ab T.bc T.pos T.heron h
  have d' : 0.567 < upperBranch x (D x) := by linarith only [d]
  rcases le_total 0.44 x with u | u
  · have good := upper_between hx hd d' (Table.high u hx').2.2.2 lo hi
    linarith only [target_lt, good, useR, charge]
  rcases le_total T.A (positiveThreshold x) with hp | hp
  · have good := upper_between hx hd d' p lo hp
    linarith only [target_lt, good, useR, charge]
  have good := upper_between hx hd (lt_trans (by norm_num) d') last lo hi
  have hc' : T.c ≤ 1.2 := by
    unfold x at u
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  have paid := triangleCharge_ge_of_area T.ab T.bc hc hc' T.pos T.heron hp
  linarith only [target_lt, good, useR, paid]

theorem long_score (hc : 1 < T.c) : 1 - √3 / 4 < T.score := by
  let x := T.c ^ 2 - 1
  obtain ⟨hx, hx'⟩ := T.long_parameter hc
  have charge : -2 / 80 ≤ T.correction :=
    charge_sum_lower_bound T.nonneg T.ab T.bc T.pos T.heron
  rcases le_total T.A (E x) with small | lo
  · have good := small_area_gap T.nonneg T.ab T.bc hc T.c_le T.pos T.radius small
    have h : 0.593 < T.A + T.S := by rw [S]; linarith only [good, T.f_le_g]
    rw [score]
    linarith only [target_lt, h, charge]
  rcases le_total T.A 0.39 with low | high
  · rw [score]
    linarith only [target_lt, T.double_charge hc lo low, charge]
  rcases le_total T.A (D x) with mid | mid
  · have good := (lower_single hx hx' lo mid).trans_le (T.branches hc).1
    have paid := charge_sum_lower_bound_of_area T.nonneg T.ab T.bc T.pos T.heron high
    rw [score, correction]
    linarith only [target_lt, good, paid]
  rcases le_or_gt T.A (H x) with h | h
  · exact T.middle_score hc mid h high
  exact T.large_score hc h (Table.all hx hx').2.2.2 (fun h => (Table.high h hx').2.2.2)

/-- The sharp local inequality, with all orientations and charges included. -/
theorem sharp : 1 - √3 / 4 ≤ T.score ∧
    (T.score = 1 - √3 / 4 ↔ T.a = 1 ∧ T.b = 1 ∧ T.c = 1) := by
  rcases le_or_gt T.c 1 with h | h
  · exact T.short_score h
  · exact ⟨(T.long_score h).le, iff_of_false (T.long_score h).ne' (fun he => h.ne' he.2.2)⟩

end Face

end SquarePacking.Piercing.Planar
