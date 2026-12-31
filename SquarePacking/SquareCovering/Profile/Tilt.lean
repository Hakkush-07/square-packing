module

public import SquarePacking.SquareCovering.Profile.Accounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The choice of row lengths and the slope increment -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction


def stretch (q : ℝ) := √(1 + q ^ 2)
def gain (q : ℝ) := 1 - 1 / stretch q

theorem stretch_sq (q : ℝ) : stretch q ^ 2 = 1 + q ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem stretch_one (q : ℝ) : 1 ≤ stretch q :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg q])
theorem stretch_pos (q : ℝ) : 0 < stretch q := zero_lt_one.trans_le (stretch_one q)
theorem stretch_gain (q : ℝ) : stretch q * gain q = stretch q - 1 := by
  rw [gain, mul_sub, mul_one, mul_one_div, div_self (stretch_pos q).ne']

theorem gain_mono {q p : ℝ} (hq : 0 ≤ q) (le : q ≤ p) : gain q ≤ gain p :=
  sub_le_sub_left (one_div_le_one_div_of_le (stretch_pos q)
    (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hq le 2]))) _

structure Timing where
  t : ℝ
  z : ℝ
  pos : 0 < t
  small : t ≤ 1 / 1000000
  lower : 4 * t ^ 3 ≤ z
  upper : z ≤ t ^ 2

namespace Timing

variable (a : Timing)

theorem zp : 0 < a.z :=
  (show 0 < 4 * a.t ^ 3 from mul_pos (by norm_num) (pow_pos a.pos 3)).trans_le a.lower
theorem tiny : a.t ^ 2 ≤ a.t / 1000000 := by
  linarith only [mul_le_mul_of_nonneg_left a.small a.pos.le]
theorem zt : a.z ≤ a.t / 1000000 := a.upper.trans a.tiny

theorem gains {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) :
    a.t ^ 2 / 4 ≤ gain q ∧ gain q ≤ 2 * a.t ^ 2 ∧ stretch q ≤ 1 + 2 * a.t ^ 2 := by
  have l := pow_le_pow_left₀ a.pos.le lo 2
  have u := pow_le_pow_left₀ (a.pos.le.trans lo) hi 2
  have one := stretch_one q
  have up : stretch q ≤ 1 + 2 * a.t ^ 2 := by
    linarith only [stretch_sq q, u, sq_nonneg (stretch q - 1)]
  have top : stretch q ≤ 3 / 2 := by linarith only [up, a.tiny, a.small]
  have pos : 0 ≤ gain q := by
    apply nonneg_of_mul_nonneg_right _ (stretch_pos q)
    rw [stretch_gain]
    exact sub_nonneg.mpr one
  have eq := congrArg (· * (stretch q + 1)) (stretch_gain q)
  have b : stretch q * (stretch q + 1) ≤ 4 := by nlinarith only [one, top]
  refine ⟨?_, ?_, up⟩
  · linarith only [l, eq, stretch_sq q, mul_le_mul_of_nonneg_right b pos]
  · linarith only [up, stretch_gain q, mul_le_mul_of_nonneg_right one pos]

theorem gain_pos {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) : 0 < gain q :=
  (div_pos (pow_pos a.pos 2) (by norm_num : (0 : ℝ) < 4)).trans_le (a.gains lo hi).1

theorem sizes {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) {N : ℕ}
    (low : 1 - gain q ≤ N * gain q) (high : N * gain q ≤ 3) :
    1 / 4 ≤ a.t ^ 2 * N ∧ a.t ^ 2 * N ≤ 12 ∧ 100 ≤ (N : ℝ) := by
  obtain ⟨u,v,-⟩ := a.gains lo hi
  have l : 1 / 4 ≤ a.t ^ 2 * N := by
    linarith only [low, v, a.tiny, a.small, mul_le_mul_of_nonneg_right v (Nat.cast_nonneg N)]
  exact ⟨l, by linarith only [high, mul_le_mul_of_nonneg_right u (Nat.cast_nonneg N)],
    by
      have b : a.t ^ 2 ≤ 1 / 400 := by linarith only [a.tiny, a.small]
      linarith only [l, mul_le_mul_of_nonneg_right b (Nat.cast_nonneg N)]⟩

def run (q : ℝ) := a.z * stretch q / gain q
def rise (q : ℝ) := gain q ^ 2 / a.z

theorem run_pos {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) : 0 < a.run q :=
  div_pos (mul_pos a.zp (stretch_pos q)) (a.gain_pos lo hi)

theorem inc (q : ℝ) : 0 ≤ a.rise q := div_nonneg (sq_nonneg _) a.zp.le
theorem rate {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) :
    a.rise q * a.z ≤ 4 * a.t ^ 4 := by
  rw [rise, div_mul_cancel₀ _ a.zp.ne']
  linarith only [pow_le_pow_left₀ (a.gain_pos lo hi).le (a.gains lo hi).2.1 2]

theorem advance {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) :
    gain q * a.run q = a.z * stretch q :=
  mul_div_cancel₀ _ (a.gain_pos lo hi).ne'

theorem ratio {q : ℝ} (lo : a.t ≤ q) (hi : q ≤ 2 * a.t) :
    a.rise q * a.run q = stretch q - 1 := by
  have hp := a.gain_pos lo hi
  have hz := a.zp
  rw [← stretch_gain, rise, run]
  field_simp

end Timing

/-- The unused width and slope reserve pay for all subsequent resets.
The lower reserve counts the remaining columns as well as the height. -/
structure State (a : Timing) where
  W : ℝ
  T : ℝ
  q : ℝ
  N : ℕ
  top : 29 ≤ a.t ^ 2 * T
  lo : a.t ≤ q
  hi : q + 20 * a.t ^ 4 * T ≤ 2 * a.t
  low : 1 - gain q < N * gain q
  high : N * gain q ≤ 3
  left : 500 * a.t + 3 * a.t * a.z * (N + 4 * T * a.z) ≤
    N - N * gain q - W
  right : N - N * gain q - W + 100 * a.t ^ 2 * a.z * T ≤ 1500 * a.t

namespace State

variable {a : Timing} (s : State a)

theorem tp : 0 < s.T := pos_of_mul_pos_right (by linarith only [s.top] :
  0 < a.t ^ 2 * s.T) (sq_nonneg _)
theorem qp : 0 < s.q := a.pos.trans_le s.lo
theorem small : s.q ≤ 2 * a.t := by
  linarith only [s.hi, mul_nonneg (pow_nonneg a.pos.le 4) s.tp.le]
theorem hp : 0 < gain s.q := a.gain_pos s.lo s.small
theorem rp : 0 < a.run s.q := a.run_pos s.lo s.small
theorem sizes : 1 / 4 ≤ a.t ^ 2 * s.N ∧ a.t ^ 2 * s.N ≤ 12 ∧ 100 ≤ (s.N : ℝ) :=
  a.sizes s.lo s.small s.low.le s.high
theorem nz : a.z * s.N ≤ 12 :=
  (mul_le_mul_of_nonneg_right a.upper (Nat.cast_nonneg s.N)).trans s.sizes.2.1
theorem slack : 500 * a.t ≤ s.N - s.N * gain s.q - s.W := by
  have := a.pos
  have := a.zp
  have := s.tp
  exact (le_add_of_nonneg_right (by positivity)).trans s.left
theorem tight : s.N - s.N * gain s.q - s.W ≤ 1500 * a.t := by
  have := a.zp
  have := s.tp
  exact (le_add_of_nonneg_right (by positivity)).trans s.right
theorem width : s.N - 4 ≤ s.W ∧ s.W ≤ s.N :=
  ⟨by linarith only [s.high, s.tight, a.small],
    by linarith only [s.slack, a.pos, mul_nonneg (Nat.cast_nonneg s.N) s.hp.le]⟩

def rows := ⌊(s.N : ℝ) / a.run s.q⌋₊

theorem reach : a.run s.q * s.rows ≤ s.N :=
  (le_div_iff₀' s.rp).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) s.rp.le))
theorem close : (s.N : ℝ) < a.run s.q * (s.rows + 1 : ℝ) :=
  (div_lt_iff₀' s.rp).mp (Nat.lt_floor_add_one _)

theorem bounds : 1 / 2 ≤ a.z * s.rows ∧ a.z * s.rows ≤ 3 := by
  have f := a.advance s.lo s.small
  have g1 := stretch_one s.q
  have gr := (a.gains s.lo s.small).2
  have g : stretch s.q ≤ 11 / 10 := by linarith only [gr.2, a.tiny, a.small]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left s.close.le s.hp.le,
      congrArg (· * (s.rows + 1 : ℝ)) f,
      mul_le_mul_of_nonneg_right g (mul_nonneg a.zp.le (Nat.cast_nonneg s.rows)),
      mul_le_mul_of_nonneg_left g a.zp.le, a.zt, a.small, s.low, gr.1, a.tiny]
  · linarith only [mul_le_mul_of_nonneg_left s.reach s.hp.le,
      congrArg (· * (s.rows : ℝ)) f,
      mul_le_mul_of_nonneg_right g1 (mul_nonneg a.zp.le (Nat.cast_nonneg s.rows)), s.high]

end State

end SquarePacking.SquareCovering.Profile
