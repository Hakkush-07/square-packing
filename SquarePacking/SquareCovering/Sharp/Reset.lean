module

public import SquarePacking.SquareCovering.Sharp.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounding and drift at the sharp width -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {u : ℝ} {s v : State a} {b : ℕ}

structure Step (s v : State a) (b : ℕ) : Prop where
  pos : 0 < b
  le : (b : ℝ) ≤ s.W
  num : (v.N : ℝ) + b = s.N + 1
  angle : v.q = s.nextSlope
  time : v.T = s.T - (s.rows - s.q + v.q * b)
  move : width v = width s + a.z * (s.rows - s.q + v.q * b) - b
  count : v.N * gain v.q ≤ 1

theorem advance (h : Scale a u) (s : State a) (long : 40 < a.t ^ 2 * s.T) :
    ∃ (v : State a) (b : ℕ), Step s v b := by
  obtain ⟨v,b,bp,bw,bn,p,te,we,c⟩ := s.reset_precise (by linarith only [long, h.rows s])
  exact ⟨v,b,bp,bw,by exact_mod_cast bn,p,te,by unfold width; rw [we]; ring,c⟩

namespace Step

variable (e : Step s v b)
include e

theorem progress : 1 / 3 ≤ a.z * (s.T - v.T) := by
  rw [e.time]
  linarith only [s.step_size, mul_nonneg (mul_nonneg a.zp.le v.qp.le) (Nat.cast_nonneg b)]

theorem ready (h : Scale a u) (r : Ready s u) : Ready v u := by
  have step := e.angle
  unfold State.nextSlope at step
  have rate : v.q + 20 * a.t ^ 4 * v.T ≤ slope a u := by
    rw [e.time]
    linarith only [step, s.slope_step, r.rate,
      mul_nonneg (pow_nonneg a.pos.le 4) (mul_nonneg v.qp.le (Nat.cast_nonneg b))]
  have up : v.q ≤ slope a u := by
    linarith only [rate, mul_nonneg (pow_nonneg a.pos.le 4) v.tp.le]
  have eq : slack v - slack s = 1 - v.N * gain v.q +
      (s.N * gain s.q - a.z * (s.rows - s.q)) - a.z * v.q * b := by
    unfold slack
    linarith only [e.move, e.num]
  have pay := mul_le_mul_of_nonneg_left e.progress (sq_nonneg a.t)
  refine ⟨rate, e.count, ?_, ?_⟩
  · have tiny : slope a u ≤ 1 := by
      unfold slope
      linarith only [mul_le_mul_of_nonneg_right h.small a.pos.le, a.small]
    linarith only [r.left, eq, s.drift.1, e.count, pay, sq_nonneg a.t,
      mul_le_mul_of_nonneg_right up (mul_nonneg a.zp.le (Nat.cast_nonneg b)),
      congrArg (slope a u * a.z * ·) e.num, mul_le_mul_of_nonneg_right tiny a.zp.le, a.upper]
  · linarith only [r.right, eq, s.drift.2, v.low, (a.gains v.lo v.small).2.1, pay,
      mul_nonneg (mul_nonneg a.zp.le v.qp.le) (Nat.cast_nonneg b), sq_nonneg a.t]

/-- The number of columns to the left of the next block is only of order
`1/t`, even though the array contains order `1/t²` columns. -/
theorem retired_count (h : Scale a u) (r : Ready s u) : a.t * b ≤ 1000 := by
  have le : s.q ≤ v.q := e.angle.symm ▸ s.next_ge
  have grew := gain_mono s.qp.le le
  have inc : v.q - s.q ≤ 8 * a.t ^ 2 := by
    rw [e.angle, State.nextSlope]
    linarith only [h.rise s]
  have diff : stretch v.q - stretch s.q ≤ 16 * a.t ^ 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < stretch v.q + stretch s.q by
      linarith only [stretch_one v.q, stretch_one s.q])
    linarith only [stretch_sq v.q, stretch_sq s.q,
      mul_le_mul inc (show v.q + s.q ≤ 4 * a.t by linarith only [v.small, s.small])
        (add_nonneg v.qp.le s.qp.le) (by positivity),
      mul_le_mul_of_nonneg_left (show 2 ≤ stretch v.q + stretch s.q by
        linarith only [stretch_one v.q, stretch_one s.q]) (pow_nonneg a.pos.le 3)]
  have gain_le : gain v.q - gain s.q ≤ 16 * a.t ^ 3 := by
    have mono : stretch s.q ≤ stretch v.q := by
      apply le_of_sq_le_sq _ (stretch_pos _).le
      rw [stretch_sq, stretch_sq]
      exact add_le_add_right (pow_le_pow_left₀ s.qp.le le 2) _
    linarith only [diff, stretch_gain s.q, stretch_gain v.q,
      mul_nonneg (sub_nonneg.mpr mono) s.hp.le,
      mul_nonneg (sub_nonneg.mpr (stretch_one v.q)) (sub_nonneg.mpr grew)]
  apply le_of_mul_le_mul_left _ a.pos
  have g := a.gains v.lo v.small
  linarith only [congrArg (· * gain v.q) e.num, v.low, r.count,
    mul_le_mul_of_nonneg_right gain_le (Nat.cast_nonneg s.N),
    mul_le_mul_of_nonneg_left s.sizes.2.1 a.pos.le, g.2.1,
    mul_le_mul_of_nonneg_right g.1 (Nat.cast_nonneg b), a.tiny, a.pos]

theorem hit (h : Scale a u) (r : Ready s u) {x y : ℝ}
    (hx : tail (width s) s.T a.z s.q x y)
    (top : y ≤ s.rows - s.q + v.q * x) : (r.block h).region x y := by
  have small := sub_pos.mpr v.wall_slack.1
  have endx : x ≤ s.N := by
    apply le_of_mul_le_mul_left _ small
    have bnd := r.room h
    unfold slack at bnd
    linarith only [mul_le_mul_of_nonneg_left top a.zp.le, hx.2.1, s.drift.1, bnd,
      mul_le_mul_of_nonneg_right (e.ready h r).tilt (mul_nonneg a.zp.le (Nat.cast_nonneg s.N)),
      s.qp, sq_nonneg a.t]
  have bound : stretch s.q - 1 ≤ s.q := by
    linarith only [(a.gains s.lo s.small).2.2, a.tiny, s.lo, a.pos]
  have near := mul_le_mul_of_nonneg_left (endx.trans s.close.le) (a.inc s.q)
  have eq := congrArg (· * (s.rows + 1 : ℝ)) (a.ratio s.lo s.small)
  rw [e.angle, State.nextSlope] at top
  refine ⟨hx.1, hx.2.1, hx.2.2.2, ?_, ?_⟩
  · change y - s.q * x ≤ s.rows * stretch s.q
    linarith only [eq, near, top, bound]
  · change y - s.q * x ≤ s.rows - s.q + a.rise s.q * x
    linarith only [top]

end Step

end SquarePacking.SquareCovering.Sharp
