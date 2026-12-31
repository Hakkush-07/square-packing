module

public import SquarePacking.SquareCovering.Profile.Cuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sharper width reserve for the half-square wall slope -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

/-- The auxiliary scale is chosen so that the tilt is `u⁻⁴`. -/
structure Scale (a : Timing) (u : ℝ) : Prop where
  large : 1000000 ≤ u
  tilt : a.t * u ^ 4 = 1
  wall : 2 * a.z = a.t ^ 2

variable {a : Timing} {u : ℝ}

namespace Scale

variable (h : Scale a u)
include h

theorem up : 0 < u := by linarith only [h.large]
theorem inv : u⁻¹ * u = 1 := inv_mul_cancel₀ h.up.ne'
theorem small : u⁻¹ ≤ 1 / 1000 := by
  apply le_of_mul_le_mul_right _ h.up
  linarith only [h.inv, h.large]

theorem low : a.t ≤ u⁻¹ := by
  apply le_of_mul_le_mul_right _ h.up
  have lt : u ≤ u ^ 4 := le_self_pow₀ (by linarith only [h.large]) (by decide)
  linarith only [mul_le_mul_of_nonneg_left lt a.pos.le, h.tilt, h.inv]

theorem square : a.t ^ 2 * u ^ 8 = 1 := by linarith only [congrArg (· ^ 2) h.tilt]

theorem rows (s : State a) : a.t ^ 2 * s.rows ≤ 6 := by
  rw [← h.wall]
  linarith only [s.bounds.2]

theorem rise (s : State a) : a.rise s.q ≤ 8 * a.t ^ 2 := by
  apply le_of_mul_le_mul_right _ a.zp
  linarith only [a.rate s.lo s.small, congrArg (a.t ^ 2 * ·) h.wall]

end Scale

/-- Stage 2 keeps a larger reserve. Use the same schedule, moving the
actual right wall out by a fixed amount throughout the slab. -/
def width (s : State a) := s.W + 600 * a.t
def slack (s : State a) := s.N - s.N * gain s.q - width s
def slope (a : Timing) (u : ℝ) := (1 + 20 * u⁻¹) * a.t

structure Ready (s : State a) (u : ℝ) : Prop where
  rate : s.q + 20 * a.t ^ 4 * s.T ≤ slope a u
  count : s.N * gain s.q ≤ 1
  left : (1 + 100 * u⁻¹) * a.t + slope a u * a.z * s.N +
    100 * a.t ^ 2 * a.z * s.T ≤ slack s
  right : slack s + 100 * a.t ^ 2 * a.z * s.T ≤ (2 + 1000 * u⁻¹) * a.t

namespace Ready

variable {s : State a} (r : Ready s u)
include r

theorem tilt : s.q ≤ slope a u := by
  linarith only [r.rate, mul_nonneg (pow_nonneg a.pos.le 4) s.tp.le]

theorem room (h : Scale a u) :
    s.q + slope a u * a.z * s.N + 4 * a.t ^ 2 ≤ slack s := by
  have lt := r.tilt
  unfold slope at lt
  linarith only [r.left, lt, mul_le_mul_of_nonneg_right h.low a.pos.le,
    sq_nonneg a.t, mul_nonneg (mul_nonneg (sq_nonneg a.t) a.zp.le) s.tp.le]

theorem bill : slack s ≤ (2 + 1000 * u⁻¹) * a.t := by
  linarith only [r.right, mul_nonneg (mul_nonneg (sq_nonneg a.t) a.zp.le) s.tp.le]

theorem bounds (h : Scale a u) : s.N - 4 ≤ width s ∧ width s ≤ s.N := by
  refine ⟨by unfold width; linarith only [s.width.1, a.pos], ?_⟩
  have v := r.room h
  unfold slack at v
  linarith only [v, s.qp, mul_nonneg (mul_nonneg (s.qp.le.trans r.tilt) a.zp.le)
    (Nat.cast_nonneg s.N), sq_nonneg a.t, mul_nonneg (Nat.cast_nonneg s.N) s.hp.le]

theorem wall (h : Scale a u) :
    a.z * stretch s.q + s.q + a.z * s.q * s.N + gain s.q ≤ slack s := by
  have g := (a.gains s.lo s.small).2
  have lt : stretch s.q ≤ 2 := by linarith only [g.2, a.tiny, a.small]
  linarith only [r.room h, mul_le_mul_of_nonneg_left lt a.zp.le, a.upper, g.1,
    mul_le_mul_of_nonneg_right r.tilt (mul_nonneg a.zp.le (Nat.cast_nonneg s.N))]

def block (h : Scale a u) : Block := s.makeAt s.rows_pos le_rfl (width s) (r.wall h)

end Ready

end SquarePacking.SquareCovering.Sharp
