module

public import SquarePacking.Deficiency.Thresholds.Gaps
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mean of the normalized threshold gaps

Write X(d) = K(d)/d^(8/3). Summing the discrete derivative of
(d−1)X(d) leaves a boundary term and a Cesàro average. This argument
does not require convergence or even boundedness of the individual gaps.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SquarePacking.Deficiency.Thresholds

private def slope (d : ℕ) : ℝ := d * ((1 + 1 / (d : ℝ)) ^ (8 / 3 : ℝ) - 1)

private theorem slope_limit : Tendsto slope atTop (𝓝 (8 / 3)) := by
  have inv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE 0)
  have derivative := Real.hasDerivAt_rpow_const (x := 1) (p := 8 / 3) (.inl one_ne_zero)
  unfold slope
  simpa only [Function.comp_def, smul_eq_mul, inv_inv, Real.one_rpow, mul_one,
    one_div] using derivative.tendsto_slope_zero.comp inv

private theorem rescale {d : ℕ} (hd : 0 < d) :
    gapRatio d = (d : ℝ) * ((1 + 1 / (d : ℝ)) ^ (8 / 3 : ℝ) * normalized (d + 1) -
      normalized d) := by
  have pd : 0 < (d : ℝ) := by exact_mod_cast hd
  have eq : 1 + 1 / (d : ℝ) = ((d + 1 : ℕ) : ℝ) / d := by
    rw [Nat.cast_add_one, add_div, div_self pd.ne']
  unfold gapRatio gap normalized
  rw [Nat.cast_sub (monotone (Nat.le_succ d)), eq, Real.div_rpow (by positivity) pd.le,
    show (5 / 3 : ℝ) = 8 / 3 - 1 by norm_num, Real.rpow_sub_one pd.ne']
  field_simp

private theorem split_gap (d : ℕ) :
    gapRatio (d + 1) =
      (↑(d + 1) * normalized (d + 1 + 1) - (d : ℝ) * normalized (d + 1)) +
      (slope (d + 1) * normalized (d + 1 + 1) - normalized (d + 1)) := by
  rw [rescale (Nat.succ_pos d), slope]
  push_cast
  ring

/-- The average starts at d = 1. Convergence of K(d)/d^(8/3)
determines this mean without a pointwise asymptotic for the gaps. -/
theorem gapRatio_cesaro {b : ℝ} (h : Tendsto normalized atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (∑ d ∈ Finset.range n, gapRatio (d + 1)) / (n : ℝ))
      atTop (𝓝 (8 / 3 * b)) := by
  have shift := tendsto_add_atTop_nat 1
  have avg := (((slope_limit.mul (h.comp shift)).sub h).comp shift).cesaro
  have lim := (h.comp shift).add avg
  rw [add_sub_cancel] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have sum := Finset.sum_range_sub (fun d : ℕ => (d : ℝ) * normalized (d + 1)) n
  simp only [Nat.cast_zero, zero_mul, sub_zero] at sum
  simp only [Function.comp_apply, split_gap, Finset.sum_add_distrib, sum]
  field_simp

end SquarePacking.Deficiency.Thresholds
