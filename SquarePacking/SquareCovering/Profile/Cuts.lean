module

public import SquarePacking.SquareCovering.Profile.Reset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full and shortened cuts with the same array of tiles -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

def tip (W T z q ω A : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ W + z * y ∧ y ≤ T ∧ q * x + ω * min x A ≤ y

def tail (W T z q : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ W + z * y ∧ y ≤ T ∧ q * x ≤ y

def retired (b T p : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ b ∧ p * x ≤ y ∧ y ≤ T

namespace State

variable {a : Timing} (s : State a)

theorem wall_slack : a.z * s.q < 1 ∧
    a.z * stretch s.q + s.q + a.z * s.q * s.N + gain s.q ≤ 500 * a.t := by
  have one : s.q ≤ 1 := by linarith only [s.small, a.small]
  have up := (a.gains s.lo s.small).2
  have g : stretch s.q ≤ 2 := by linarith only [up.2, a.tiny, a.small]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left one a.zp.le, a.zt, a.small], by
    linarith only [mul_le_mul_of_nonneg_left g a.zp.le, s.small, a.zt, up.1, a.tiny,
      mul_le_mul_of_nonneg_left s.nz s.qp.le, a.pos]⟩

def makeAt {m : ℕ} (hm : 0 < m) (le : m ≤ s.rows) (W : ℝ)
    (room : a.z * stretch s.q + s.q + a.z * s.q * s.N + gain s.q ≤
      s.N - s.N * gain s.q - W) : Block where
  M := m
  N := s.N
  W := W
  z := a.z
  q := s.q
  g := stretch s.q
  r := a.run s.q
  ω := a.rise s.q
  hm := hm
  hn := by exact_mod_cast (show (0 : ℝ) < s.N by linarith only [s.sizes.2.2])
  hz := a.zp.le
  hq := s.qp.le
  hg := stretch_one _
  hr := s.rp
  hw := a.inc _
  sq := stretch_sq _
  drift := by
    rw [← stretch_gain, mul_assoc, a.advance s.lo s.small]
    ring
  rise := a.ratio s.lo s.small
  length := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) s.rp.le).trans s.reach
  slack := by
    have g := stretch_gain s.q
    have v := mul_le_mul_of_nonneg_left
      (show W + a.z * stretch s.q + s.q + a.z * s.q * s.N + gain s.q ≤
        s.N - s.N * gain s.q by linarith only [room]) (stretch_pos s.q).le
    linarith only [v, g, congrArg (· * (s.N : ℝ)) g]
  shallow := s.wall_slack.1

def make {m : ℕ} (hm : 0 < m) (le : m ≤ s.rows) : Block :=
  s.makeAt hm le s.W (s.wall_slack.2.trans s.slack)

theorem bill {m : ℕ} (hm : 0 < m) (le : m ≤ s.rows) :
    m * (s.N : ℝ) ≤ s.W * (m - s.q) + a.z * (m - s.q) ^ 2 / 2 +
      a.rise s.q * (a.run s.q * m * s.N - (a.run s.q * m) ^ 2 / 2) +
      1510 * a.t * m + 50 * a.t * s.N := by
  let b := s.make hm le
  have width : (s.N : ℝ) ≤ s.W + (stretch s.q - 1) * s.N + 1500 * a.t := by
    have hg : gain s.q ≤ stretch s.q - 1 := by
      linarith only [stretch_gain s.q, mul_le_mul_of_nonneg_right (stretch_one s.q) s.hp.le]
    linarith only [s.tight, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg s.N)]
  have h : a.z * m ≤ 4 := by
    linarith only [s.bounds.2, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) a.zp.le]
  have small : s.q ^ 2 ≤ a.t := by
    linarith only [pow_le_pow_left₀ s.qp.le s.small 2, a.tiny, a.pos]
  have v := b.charge (F := m - s.q) a.pos.le width s.width.2 h small
    (show (m : ℝ) - 10 * a.t ≤ m - s.q by linarith only [s.small, a.pos])
    (sub_le_self _ s.qp.le)
  rw [← b.rebate] at v
  exact v

theorem short_hit {m : ℕ} (hm : 0 < m) (le : m ≤ s.rows) {x y : ℝ}
    (h : tail s.W s.T a.z s.q x y)
    (top : y ≤ m - s.q + s.q * x + a.rise s.q * min x (a.run s.q * m)) :
    (s.make hm le).region x y := by
  have v := congrArg (· * (m : ℝ)) (a.ratio s.lo s.small)
  refine ⟨h.1, h.2.1, h.2.2.2, ?_, ?_⟩
  · change y - s.q * x ≤ m * stretch s.q
    linarith only [top, v, s.qp, mul_le_mul_of_nonneg_left
      (min_le_right x (a.run s.q * m)) (a.inc s.q)]
  · change y - s.q * x ≤ m - s.q + a.rise s.q * x
    linarith only [top, mul_le_mul_of_nonneg_left (min_le_left x (a.run s.q * m)) (a.inc s.q)]

theorem rows_pos : 0 < s.rows := by exact_mod_cast (by linarith only [s.full_height, s.qp] :
  (0 : ℝ) < s.rows)

theorem full_hit (hT : (s.rows : ℝ) ≤ s.T) {x y : ℝ} (h : tail s.W s.T a.z s.q x y)
    (top : y ≤ s.rows - s.q + s.nextSlope * x) : (s.make s.rows_pos le_rfl).region x y := by
  have up := s.next_le hT
  have qp := s.qp.trans_le s.next_ge
  have small : a.z * s.nextSlope < 1 := by
    linarith only [mul_le_mul_of_nonneg_left (show s.nextSlope ≤ 1 by
      linarith only [up, a.small]) a.zp.le, a.zt, a.small]
  have endx : x ≤ s.N := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr small)
    linarith only [mul_le_mul_of_nonneg_left top a.zp.le, h.2.1, s.drift.1, s.slack,
      mul_le_mul_of_nonneg_left s.nz qp.le, up, a.pos]
  have bound : stretch s.q - 1 ≤ s.q := by
    linarith only [(a.gains s.lo s.small).2.2, a.tiny, s.lo, a.pos]
  have near := mul_le_mul_of_nonneg_left (endx.trans s.close.le) (a.inc s.q)
  have e := congrArg (· * (s.rows + 1 : ℝ)) (a.ratio s.lo s.small)
  change y ≤ s.rows - s.q + (s.q + a.rise s.q) * x at top
  refine ⟨h.1, h.2.1, h.2.2.2, ?_, ?_⟩
  · change y - s.q * x ≤ s.rows * stretch s.q
    linarith only [e, near, top, bound]
  · change y - s.q * x ≤ s.rows - s.q + a.rise s.q * x
    linarith only [top]

end State

end SquarePacking.SquareCovering.Profile
