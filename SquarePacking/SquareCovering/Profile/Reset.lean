module

public import SquarePacking.SquareCovering.Profile.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform rounding control through all full blocks -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

namespace State

variable {a : Timing} (s : State a)

def nextSlope := s.q + a.rise s.q

theorem step_size : 1 / 3 ≤ a.z * (s.rows - s.q : ℝ) := by
  have sm : s.q ≤ 1 := by linarith only [a.small, s.small]
  linarith only [mul_le_mul_of_nonneg_left sm a.zp.le, a.zt, a.small, s.bounds.1]

theorem full_height : 0 < s.rows - s.q :=
  pos_of_mul_pos_right (by linarith only [s.step_size] :
    0 < a.z * (s.rows - s.q : ℝ)) a.zp.le

theorem slope_step : a.rise s.q ≤ 20 * a.t ^ 4 * (s.rows - s.q) := by
  apply le_of_mul_le_mul_left _ a.zp
  linarith only [a.rate s.lo s.small, mul_le_mul_of_nonneg_left s.step_size
    (pow_nonneg a.pos.le 4), pow_nonneg a.pos.le 4]

theorem reserve :
    s.nextSlope + 20 * a.t ^ 4 * (s.T - (s.rows - s.q)) ≤ 2 * a.t := by
  unfold nextSlope
  linarith only [s.hi, s.slope_step]

theorem next_ge : s.q ≤ s.nextSlope := le_add_of_nonneg_right (a.inc _)

theorem next_le (h : (s.rows : ℝ) ≤ s.T) : s.nextSlope ≤ 2 * a.t := by
  have le : (s.rows : ℝ) - s.q ≤ s.T := by linarith only [h, s.qp]
  linarith only [s.reserve, mul_nonneg (pow_nonneg a.pos.le 4) (sub_nonneg.mpr le)]

theorem drift :
    0 ≤ s.N * gain s.q - a.z * (s.rows - s.q) ∧
    s.N * gain s.q - a.z * (s.rows - s.q) ≤ 10 * a.t ^ 2 := by
  have e := a.advance s.lo s.small
  have g := (a.gains s.lo s.small).2.2
  have g' : stretch s.q ≤ 2 := by linarith only [g, a.tiny, a.small]
  have d := congrArg (· * (s.rows : ℝ)) e
  have pay := mul_le_mul s.bounds.2 (show stretch s.q - 1 ≤ 2 * a.t ^ 2 by
    linarith only [g]) (sub_nonneg.mpr (stretch_one s.q)) (by norm_num)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left s.reach s.hp.le, d,
      mul_le_mul_of_nonneg_right (stretch_one s.q) (mul_nonneg a.zp.le (Nat.cast_nonneg s.rows)),
      mul_pos a.zp s.qp]
  · linarith only [mul_le_mul_of_nonneg_left s.close.le s.hp.le, d, e, pay,
      mul_le_mul_of_nonneg_left g' a.zp.le, a.upper, mul_le_mul_of_nonneg_left
        (show s.q ≤ 1 by linarith only [s.small, a.small]) a.zp.le, sq_nonneg a.t]

/-- Stop before a reset if fewer than thirty nominal widths would remain.
Every reset preserves the same two error bounds independently of how many
blocks have already been used. -/
theorem reset_precise (room : 30 ≤ a.t ^ 2 * (s.T - s.rows)) :
    ∃ (u : State a) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ s.W ∧
      u.N + b = s.N + 1 ∧ u.q = s.nextSlope ∧
      u.T = s.T - (s.rows - s.q + u.q * b) ∧
      u.W = s.W + a.z * (s.rows - s.q + u.q * b) - b ∧ u.N * gain u.q ≤ 1 := by
  have ht := a.pos
  have hz := a.zp
  have le : (s.rows : ℝ) ≤ s.T := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (by linarith only [room] :
      0 ≤ a.t ^ 2 * (s.T - s.rows)) (by positivity))
  let p := s.nextSlope
  have lo : a.t ≤ p := s.lo.trans s.next_ge
  have hi : p ≤ 2 * a.t := s.next_le le
  have hp := ht.trans_le lo
  have h := a.gain_pos lo hi
  let n := ⌊1 / gain p⌋₊
  have up : n * gain p ≤ 1 := (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  have down : 1 - gain p < n * gain p := by
    linarith only [(div_lt_iff₀ h).mp (Nat.lt_floor_add_one (1 / gain p)),
      show (⌊1 / gain p⌋₊ : ℝ) = n by rfl]
  have nn := (a.sizes lo hi down.le (by linarith only [up])).2.2
  have dec : n ≤ s.N := by
    have inc := gain_mono s.qp.le s.next_ge
    have lt : (n : ℝ) < s.N + 1 := by
      apply lt_of_mul_lt_mul_right _ s.hp.le
      linarith only [s.low, up, mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg n),
        show gain s.nextSlope = gain p by rfl]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt)
  let b := s.N + 1 - n
  have eq : n + b = s.N + 1 := by unfold b; omega
  have be : (n : ℝ) + b = s.N + 1 := by exact_mod_cast eq
  have bw : (b : ℝ) ≤ s.W := by linarith only [be, nn, s.width.1]
  have bn := bw.trans s.width.2
  let D := (s.rows : ℝ) - s.q + p * b
  let U := s.T - D
  let V := s.W + a.z * D - b
  have dp : (s.rows : ℝ) - s.q ≤ D := le_add_of_nonneg_right (by positivity)
  have wide := mul_le_mul_of_nonneg_left bn (sq_nonneg a.t)
  have bnd : a.t ^ 2 * b ≤ 12 := wide.trans s.sizes.2.1
  have top : 29 ≤ a.t ^ 2 * U := by
    have cost := mul_le_mul hi bnd (by positivity) (by positivity)
    unfold U D
    linarith only [room, cost, a.small, mul_nonneg (sq_nonneg a.t) s.qp.le]
  have slope : p + 20 * a.t ^ 4 * U ≤ 2 * a.t := by
    unfold U p
    linarith only [s.reserve, mul_le_mul_of_nonneg_left dp (pow_nonneg ht.le 4)]
  have amount : 1 / 3 ≤ a.z * D :=
    s.step_size.trans (mul_le_mul_of_nonneg_left dp hz.le)
  have left : 500 * a.t + 3 * a.t * a.z * (n + 4 * U * a.z) ≤ n - n * gain p - V := by
    have old := s.left
    have pay := mul_le_mul_of_nonneg_left amount (mul_nonneg ht.le hz.le)
    have sub := mul_le_mul_of_nonneg_right hi (mul_nonneg hz.le (Nat.cast_nonneg b))
    have eq' := congrArg (a.t * a.z * ·) be
    unfold U V
    unfold D at pay ⊢
    linarith only [old, s.drift.1, up, be, pay, sub, eq', mul_pos ht hz,
      mul_nonneg (mul_pos ht hz).le (Nat.cast_nonneg b)]
  have right : n - n * gain p - V + 100 * a.t ^ 2 * a.z * U ≤ 1500 * a.t := by
    have pay := mul_le_mul_of_nonneg_left amount (sq_nonneg a.t)
    have h' := (a.gains lo hi).2.1
    unfold U V
    unfold D at pay ⊢
    linarith only [s.right, s.drift.2, be, pay, down, h', sq_nonneg a.t,
      mul_nonneg (mul_pos hz hp).le (Nat.cast_nonneg b)]
  exact ⟨⟨V, U, p, n, top, lo, slope, down, by linarith only [up], left, right⟩,
    b, by unfold b; omega, bw, eq, rfl, rfl, rfl, up⟩

theorem reset (room : 30 ≤ a.t ^ 2 * (s.T - s.rows)) :
    ∃ (u : State a) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ s.W ∧
      u.N + b = s.N + 1 ∧ u.q = s.nextSlope ∧
      u.T = s.T - (s.rows - s.q + u.q * b) ∧
      u.W = s.W + a.z * (s.rows - s.q + u.q * b) - b := by
  obtain ⟨u,b,hb,bw,bn,p,te,we,_⟩ := s.reset_precise room
  exact ⟨u,b,hb,bw,bn,p,te,we⟩

end State
end SquarePacking.SquareCovering.Profile
