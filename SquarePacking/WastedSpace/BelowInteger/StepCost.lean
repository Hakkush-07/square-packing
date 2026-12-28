module

public import SquarePacking.WastedSpace.BelowInteger.BlockStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One cost bound for ordinary and clipped blocks -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.BelowInteger.Block

/-- Use U as a common upper bound on the number of rows. The first
two terms give the leading cost. The rest allow for rounding and clipping. -/
def stepCost (z g U : ℝ) :=
  U * pad z g + U * q g * (lift z g + q g * d z g) / z +
    z / (2 * d z (g + κ z g)) +
    pad z g * (lift z g + q g * d z g) / d z g + z * pad z g ^ 2 / (2 * d z g)

variable {χ z s g U : ℝ} {j M B P : ℕ}

theorem Ready.cost (h : Ready χ z s g j M B)
    (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (cap : (M : ℝ) ≤ U)
    (low : -z ≤ residual χ z s g M B P) (high : residual χ z s g M B P ≤ 0) :
    loss χ z s g M B P ≤ stepCost z g U := by
  have pp := hg.trans_le (pad_ge hz hg hd)
  have pq := q_pos hg
  have pe := h.nonneg hg hd
  have ps := pe.trans h.slack
  have pu := (Nat.cast_nonneg M).trans cap
  have pb : 0 ≤ (M : ℝ) - B := sub_nonneg.mpr (Nat.cast_le.mpr (h.start_lt hg hd).le)
  have lead : (M - (B : ℝ)) * q g * entry χ z s g M B / z ≤
      U * q g * (lift z g + q g * d z g) / z := by
    have le := (sub_le_self (M : ℝ) (Nat.cast_nonneg B)).trans cap
    have sl := h.slack
    gcongr
  have correction : residual χ z s g M B P ^ 2 / (2 * z * d z (g + κ z g)) ≤
      z / (2 * d z (g + κ z g)) := by
    have abs : |residual χ z s g M B P| ≤ z := abs_le.mpr ⟨low,high.trans hz.le⟩
    apply (div_le_div_of_nonneg_right (sq_le_sq.mpr (abs.trans (le_abs_self _)))
      (show 0 ≤ 2 * z * d z (g + κ z g) by positivity)).trans_eq
    field_simp
  unfold loss stepCost
  linarith only [lead,correction,mul_le_mul_of_nonneg_right cap pp.le,
    show 0 ≤ entry χ z s g M B ^ 2 / (2 * z * d z g) by positivity,
    show 0 ≤ pad z g * (lift z g + q g * d z g) / d z g by positivity,
    show 0 ≤ z * pad z g ^ 2 / (2 * d z g) by positivity]

theorem Ready.last_cost (h : Ready χ z s g j M B)
    (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (cap : (M : ℝ) ≤ U) (short : (B : ℝ) + duration z g P ≤ M) :
    lastLoss χ z s g M B P ≤ stepCost z g U := by
  have pp := hg.trans_le (pad_ge hz hg hd)
  have pq := q_pos hg
  have pe := h.nonneg hg hd
  have ps := pe.trans h.slack
  have pu := (Nat.cast_nonneg M).trans cap
  have lead : M * a g + B * q g + q g * duration z g P ≤ U := by
    have b := mul_le_mul_of_nonneg_right short pq.le
    unfold q at b ⊢
    linarith only [b,cap]
  have width : P * pitch g / d z g ≤ U * q g / z := by
    rw [div_le_div_iff₀ hd hz]
    have dur : duration z g P ≤ U := by linarith only [short,cap,Nat.cast_nonneg (α := ℝ) B]
    linarith only [stop_eq hz hg hd P,mul_le_mul_of_nonneg_left dur (mul_pos pq hd).le]
  have mixed : P * pitch g * entry χ z s g M B / d z g ≤
      U * q g * (lift z g + q g * d z g) / z := by
    rw [mul_div_right_comm, mul_div_right_comm (U * q g)]
    exact mul_le_mul width h.slack pe (by positivity)
  have extra := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.slack pp.le) hd.le
  unfold lastLoss stepCost
  rw [add_mul (P * pitch g), add_div]
  linarith only [mixed,extra,mul_le_mul_of_nonneg_right lead pp.le,
    show 0 ≤ z / (2 * d z (g + κ z g)) by positivity]

end SquarePacking.WastedSpace.BelowInteger.Block
