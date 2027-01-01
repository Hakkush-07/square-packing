module

public import SquarePacking.Deficiency.Rectangle.RowBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scale tests for the ordered covering

Choose the clipping floor by dividing the change of weights by a fixed
tolerance. The resulting first-moment cost is small since E/H tends to zero. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Ordered

namespace Wide

open Tall Filter Topology

def peakScale (C M : ℝ) := 9 * C * M
def squareScale (C G M : ℝ) := 108 * G * C * M
def floorScale (A d E : ℝ) := 6 * A / d / Tall.height E * rate E

theorem fit {C G M d p : ℝ} (pc : 0 < C) (pg : 0 < G) (pm : 0 < M)
    (pd : 0 < d) (sd : d ≤ 1 / 200) (pp : 0 < p) :
    ∀ᶠ E in atTop,
    Fit (Tall.height E) (size C M E) (M * rate E) (travel C G M E) (G * size C M E)
      (peakScale C M) d (rate E) (squareScale C G M) (floorScale (peakScale C M) d E) p := by
  let A := peakScale C M
  let q := squareScale C G M
  have pa : 0 < A := by unfold A peakScale; positivity
  have pq : 0 < q := by unfold q squareScale; positivity
  have z := size_limit C M
  have tp := (tendsto_const_nhds (x := 6 * A / d)).div_atTop height_growth
  have cl := (travel_limit C G M).const_mul (6 * A / d * 54)
  have cost := ((anchor_limit.add (z.mul rate_limit)).const_mul G)
  have pitch := (((rate_limit.mul z).const_mul (5 * G)).add ((z.mul cost).const_mul 33)).const_mul A
  have sm := rate_limit.const_mul A
  have en := rate_limit.const_mul q
  have ch := z.const_mul G
  have scale := z.const_mul 360
  simp only [mul_zero, add_zero] at cl pitch sm en ch scale
  filter_upwards [eventually_gt_atTop (0 : ℝ), height_growth.eventually (eventually_gt_atTop 0),
    tp.eventually (ge_mem_nhds pp), sm.eventually (ge_mem_nhds pd),
    en.eventually (ge_mem_nhds pd), ch.eventually (ge_mem_nhds pd),
    scale.eventually (ge_mem_nhds pd), pitch.eventually (ge_mem_nhds pd),
    cl.eventually (ge_mem_nhds pd), (relative_limit C G M).eventually (ge_mem_nhds pd),
    (trimming_limit C G M).eventually (ge_mem_nhds pd)]
    with E pe ph floor small tiny charge scale bud clip rel trim
  have v : 0 < rate E := by unfold rate; positivity
  refine ⟨pd, sd, v, pa, pq, pp, mul_nonneg (by positivity) v.le,
    mul_le_mul_of_nonneg_right floor v.le, ?_, ?_, small, ?_, tiny, charge, scale, ?_, ?_,
    rel, (div_le_iff₀ v).mp trim⟩
  · unfold size peakScale
    apply le_of_eq
    field_simp
  · unfold size floorScale peakScale
    apply le_of_eq
    field_simp
  · unfold size squareScale
    apply le_of_eq
    field_simp
  · apply le_trans _ bud
    unfold A travel pitchBudget
    exact le_of_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_right clip v.le)
  exact le_of_eq (by unfold floorScale A; ring)

theorem cap_fit (A : ℝ) :
    ∀ᶠ E : ℝ in atTop, 0 < E ^ (-1 / 12 : ℝ) ∧ E ^ (-1 / 12 : ℝ) ≤ Real.pi / 8 ∧
      A * rate E ≤ E ^ (-5 / 6 : ℝ) ∧ E ^ (-5 / 6 : ℝ) ≤ E ^ (-1 / 12 : ℝ) := by
  have dv := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)
  have gv := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    dv.eventually (ge_mem_nhds (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 8))),
    gv.eventually (eventually_ge_atTop A)] with E he small bound
  have pe := zero_lt_one.trans_le he
  refine ⟨Real.rpow_pos_of_pos pe _, by rwa [neg_div], ?_,
    Real.rpow_le_rpow_of_exponent_le he (by norm_num)⟩
  rw [rate, mul_one_div, div_le_iff₀ (by positivity), ← Real.rpow_add pe,
    show (-5 / 6 : ℝ) + 5 / 3 = 5 / 6 by norm_num]
  exact bound

end Wide

end SquarePacking.Deficiency.Rectangle
