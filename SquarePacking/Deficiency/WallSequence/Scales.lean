module

public import SquarePacking.Deficiency.WallSequence.Prices
public import SquarePacking.Deficiency.WallAllocation.Straight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small exclusions in both directions on a strict packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

theorem growth {c : ℝ} (pc : 0 < c) :
    Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
  Tendsto.const_mul_atTop pc ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    tendsto_natCast_atTop_atTop)

theorem room {c : ℝ} (_pc : 0 < c) (T : ℝ) :
    ∀ᶠ k : ℕ in atTop, T * (c * (k : ℝ) ^ (3 / 8 : ℝ)) ^ 2 ≤ k := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (T * c ^ 2)),
    eventually_gt_atTop 0] with k hk pk
  have kp : 0 < (k : ℝ) := by exact_mod_cast pk
  change T * c ^ 2 ≤ (k : ℝ) ^ (1 / 4 : ℝ) at hk
  rw [mul_pow, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast kp.le, ← Real.rpow_add kp,
    show (1 / 4 : ℝ) + 3 / 8 * ↑(2 : ℕ) = 1 by norm_num, Real.rpow_one]

theorem section_small {ε : ℝ} (pe : 0 < ε) (C B : ℝ) :
    ∀ᶠ E : ℝ in atTop, C / E ^ (-5 / 6 : ℝ) + B ≤ ε * E := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually
    (eventually_ge_atTop (2 * C / ε)), eventually_ge_atTop (2 * B / ε),
    eventually_gt_atTop 0] with E hi big pos
  have eq : E * E ^ (-5 / 6 : ℝ) = E ^ (1 / 6 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one pos.ne']
    norm_num
  have first : C / E ^ (-5 / 6 : ℝ) ≤ ε * E / 2 := by
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, mul_assoc, eq]
    linarith [(div_le_iff₀ pe).mp hi]
  linarith [(div_le_iff₀ pe).mp big]

/-- Use threshold ε on the height of the ordered tests and εdR on a
sampled column. The corresponding widths have different normalizations. -/
def Widths (E k ε C V : ℝ) :=
  let e := E ^ (-1 / 3 : ℝ)
  let W := E ^ (1 / 8 : ℝ)
  let R := E / e
  let d := e ^ 2
  ∀ w ∈ Icc (0 : ℝ) E,
    let bound := fun H => ENNReal.ofReal (ε / 2 * R) +
      (ENNReal.ofReal ((2 * W + 2) * C * ((diskArea 200).toReal * w)) +
        ENNReal.ofReal (V * w ^ 2)) / ENNReal.ofReal H
    bound ε ≤ ENNReal.ofReal (ε * k) ∧
      bound (ε * (d * R)) ≤ ENNReal.ofReal (ε * (E / d))

private theorem estimate {E ε T R H X : ℝ} (rx : R ≤ X) (pe : 0 < ε)
    (ph : 0 < H) (pr : 0 ≤ R) (size : T * E ^ 2 ≤ ε / 2 * X * H)
    {b : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal (T * E ^ 2)) :
    ENNReal.ofReal (ε / 2 * R) + b / ENNReal.ofReal H ≤ ENNReal.ofReal (ε * X) := by
  have px := pr.trans rx
  have half : b / ENNReal.ofReal H ≤ ENNReal.ofReal (ε / 2 * X) := by
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr ph).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by positivity)]
    exact hb.trans (ENNReal.ofReal_le_ofReal size)
  refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left rx
    (by positivity : 0 ≤ ε / 2))) half).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem widths {c ε C V : ℝ} (pc : 0 < c) (pe : 0 < ε) (pC : 0 < C) (pV : 0 < V) :
    ∀ᶠ k : ℕ in atTop, Widths (c * (k : ℝ) ^ (3 / 8 : ℝ)) k ε C V := by
  let T := 4 * C * (diskArea 200).toReal + V
  filter_upwards [room pc 1, room pc (2 * T / ε ^ 2), (growth pc).eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually
      (eventually_ge_atTop (2 * T / ε ^ 2))), (growth pc).eventually (eventually_ge_atTop 1)]
    with k board wide fine one
  let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
  change 1 ≤ E at one
  have pos : 0 < E := zero_lt_one.trans_le one
  change 2 * T / ε ^ 2 ≤ E ^ (1 / 3 : ℝ) at fine
  unfold Widths
  intro e W R d w hw bound
  have ep : 0 < e := Real.rpow_pos_of_pos pos _
  have eu : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  have el : 1 ≤ E * e := by
    have eq : E * e = E ^ (2 / 3 : ℝ) := by
      rw [show e = E ^ (-1 / 3 : ℝ) from rfl, mul_comm, ← Real.rpow_add_one pos.ne']
      norm_num
    rw [eq]
    exact Real.one_le_rpow one (by norm_num)
  have small : W ≤ E := Real.rpow_le_self_of_one_le one (by norm_num)
  have cost : ENNReal.ofReal ((2 * W + 2) * C * ((diskArea 200).toReal * w)) +
      ENNReal.ofReal (V * w ^ 2) ≤ ENNReal.ofReal (T * E ^ 2) := by
    have nw : 0 ≤ w := hw.1
    have pw : 0 < W := Real.rpow_pos_of_pos pos _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * E * C * ((diskArea 200).toReal * E) + V * E ^ 2 := by
        have we : 2 * W + 2 ≤ 4 * E := by linarith
        have ww : w ≤ E := hw.2
        gcongr
      _ = T * E ^ 2 := by unfold T; ring
  have nr : 0 ≤ R := div_nonneg pos.le ep.le
  have pd : 0 < d := sq_pos_of_pos ep
  constructor
  · apply estimate (E := E) (T := T) _ pe pe nr _ cost
    · change E / e ≤ (k : ℝ)
      rw [div_le_iff₀ ep]
      change 1 * E ^ 2 ≤ (k : ℝ) at board
      nlinarith [mul_le_mul_of_nonneg_right board ep.le, mul_le_mul_of_nonneg_left el pos.le]
    · change 2 * T / ε ^ 2 * E ^ 2 ≤ (k : ℝ) at wide
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at wide
      linarith
  · have rp : 0 < R := div_pos pos ep
    apply estimate (E := E) (T := T) _ pe (by positivity) nr _ cost
    · exact div_le_div_of_nonneg_left pos.le pd (by unfold d; nlinarith)
    · rw [show ε / 2 * (E / d) * (ε * (d * R)) = ε ^ 2 / 2 * E ^ 2 / e by
            change ε / 2 * (E / d) * (ε * (d * (E / e))) = _
            field_simp]
      have f := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp fine
      have pow : e = (E ^ (1 / 3 : ℝ))⁻¹ := by
        change E ^ (-1 / 3 : ℝ) = _
        rw [neg_div, Real.rpow_neg pos.le]
      rw [pow, div_inv_eq_mul]
      linarith [mul_le_mul_of_nonneg_right f (sq_nonneg E)]

end SquarePacking.Deficiency.WallSequence
