module

public import SquarePacking.SquareCovering.Sharp.Reset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area between successive cuts at the actual wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

/-- The straight-cut area of `Profile.straight_area` with the triangular
correction measured at the intercept. This polynomial telescopes exactly
in our accounting. In particular, the intercept changes at every cut. -/
def area (W T q z : ℝ) := W * T + z * T ^ 2 / 2 - q * W ^ 2 / 2

theorem area_correction {W T q z : ℝ} (hz : z * q < 1) :
    area W T q z - (W * T + z * T ^ 2 / 2 - q * W ^ 2 / (2 * (1 - z * q))) =
      z * q ^ 2 * W ^ 2 / (2 * (1 - z * q)) := by
  unfold area
  have := (sub_pos.mpr hz).ne'
  field_simp
  ring

theorem retire {V T b p z : ℝ} (hb : b ≤ V) (h : 0 ≤ b) (hz : 0 ≤ z) (hp : 0 ≤ p) :
    area (V + z * p * b - b) (T - p * b) p z + (b * T - p * b ^ 2 / 2) ≤ area V T p z := by
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr hb)
    (show V - b ≤ V + z * p * b - b by linarith only [mul_nonneg (mul_nonneg hz hp) h]) 2
  unfold area
  linarith only [mul_le_mul_of_nonneg_left sq hp, mul_nonneg hz (sq_nonneg (p * b))]

variable {a : Timing} {s v : State a} {u : ℝ} {b : ℕ}

/-- Use the gain from the change of slope to pay for the quadratic
term due to the wall. -/
theorem rebate (h : Scale a u) (r : Ready s u) :
    s.rows * (s.N : ℝ) ≤ width s * s.rows + a.z * (s.rows : ℝ) ^ 2 / 2 +
      a.rise s.q * (s.N : ℝ) ^ 2 / 2 + (2 + 1000 * u⁻¹) * a.t * s.rows + 36 := by
  have err : a.z * s.q ^ 2 * (s.rows : ℝ) ^ 2 ≤ 72 := by
    have q : s.q ^ 2 * s.rows ≤ 24 := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.qp.le s.small 2)
        (Nat.cast_nonneg s.rows), h.rows s]
    linarith only [mul_le_mul s.bounds.2 q (by positivity) (by norm_num)]
  have pay := (r.block h).full_rebate
  dsimp only [Ready.block, State.makeAt] at pay
  rw [stretch_sq] at pay
  have gap : gain s.q ≤ stretch s.q - 1 := by
    linarith only [stretch_gain s.q, mul_le_mul_of_nonneg_right (stretch_one s.q) s.hp.le]
  have bill := r.bill
  unfold slack at bill
  linarith only [pay, err, mul_le_mul_of_nonneg_right gap
    (mul_nonneg (Nat.cast_nonneg s.rows) (Nat.cast_nonneg s.N)),
    mul_le_mul_of_nonneg_right bill (Nat.cast_nonneg s.rows)]

/-- The positive cross term `q W z F` from the outgoing triangular cut
cancels the loss `q W`: the wall advances almost exactly one unit. -/
theorem sweep (h : Scale a u) (r : Ready s u) :
    let F := (s.rows : ℝ) - s.q
    let V := width s + a.z * F
    width s * s.rows + a.z * (s.rows : ℝ) ^ 2 / 2 + a.rise s.q * (s.N : ℝ) ^ 2 / 2 +
      area V (s.T - F) s.nextSlope a.z ≤ area (width s) s.T s.q a.z + 600 := by
  intro F V
  have one : s.q ≤ 1 := by linarith only [s.small, a.small]
  have wp : 0 ≤ width s := by linarith only [(r.bounds h).1, s.sizes.2.2]
  have low : s.N - 4 ≤ V := by
    unfold V F
    linarith only [(r.bounds h).1, s.step_size]
  have high : V ≤ s.N := by
    have bnd := r.room h
    unfold slack at bnd
    unfold V F
    linarith only [bnd, s.drift.1, sq_nonneg a.t, s.qp,
      mul_nonneg (mul_nonneg (s.qp.le.trans r.tilt) a.zp.le) (Nat.cast_nonneg s.N)]
  have gap : (s.N : ℝ) ^ 2 - V ^ 2 ≤ 8 * s.N := by
    linarith only [pow_le_pow_left₀ (show (0 : ℝ) ≤ s.N - 4 by
      linarith only [s.sizes.2.2]) low 2]
  have rise : a.rise s.q * ((s.N : ℝ) ^ 2 - V ^ 2) ≤ 768 := by
    linarith only [mul_le_mul_of_nonneg_left gap (a.inc s.q),
      mul_le_mul_of_nonneg_right (h.rise s) (Nat.cast_nonneg s.N), s.sizes.2.1]
  have lost : 1 - a.z * F ≤ 12 * a.t ^ 2 := by
    unfold F
    linarith only [s.low, (a.gains s.lo s.small).2.1, s.drift.2]
  have cross : s.q * width s * (1 - a.z * F) ≤ 144 := by
    have le : s.q * width s ≤ s.N := by
      linarith only [mul_le_mul_of_nonneg_right one wp, (r.bounds h).2]
    linarith only [mul_le_mul_of_nonneg_left lost (mul_nonneg s.qp.le wp),
      mul_le_mul_of_nonneg_left le (sq_nonneg a.t), s.sizes.2.1]
  have cut : a.z * (s.rows : ℝ) ^ 2 - a.z * F ^ 2 ≤ 6 := by
    unfold F
    linarith only [s.bounds.2, mul_le_mul_of_nonneg_right one
      (mul_nonneg a.zp.le (Nat.cast_nonneg s.rows)), mul_nonneg a.zp.le (sq_nonneg s.q)]
  have extra := mul_nonneg s.qp.le (sq_nonneg (a.z * F))
  unfold area State.nextSlope
  unfold V at rise ⊢
  have eq : (s.rows : ℝ) = F + s.q := by unfold F; ring
  rw [eq] at cut ⊢
  linarith only [cross, rise, cut, extra]

theorem Step.charge (e : Step s v b) (h : Scale a u) (r : Ready s u) :
    s.rows * (s.N : ℝ) + (b * (s.T - (s.rows - s.q)) - v.q * (b : ℝ) ^ 2 / 2) +
      area (width v) v.T v.q a.z ≤ area (width s) s.T s.q a.z +
      (2 + 1000 * u⁻¹) * a.t * s.rows + 1000 := by
  let F := (s.rows : ℝ) - s.q
  have bw : (b : ℝ) ≤ width s + a.z * F := by
    unfold width F
    linarith only [e.le, a.pos, s.step_size]
  have col := retire (T := s.T - F) bw (Nat.cast_nonneg b) a.zp.le v.qp.le
  rw [show width s + a.z * F + a.z * v.q * b - b = width v by rw [e.move]; unfold F; ring,
    show s.T - F - v.q * b = v.T by rw [e.time]; unfold F; ring] at col
  have block := sweep h r
  dsimp only at block
  rw [← e.angle] at block
  unfold F at col
  linarith only [rebate h r, block, col]

end SquarePacking.SquareCovering.Sharp
