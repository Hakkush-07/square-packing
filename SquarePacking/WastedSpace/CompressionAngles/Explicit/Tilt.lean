module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Strips
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit common tilt without a root search -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

/-- Set the cosine loss directly. The upper estimate for the slope
retains the first correction in 1 / t. -/
private theorem second {q : ℝ} (qp : 0 < q) (ql : q ≤ 0.026) :
    ∃ p d : ℝ, 0 < p ∧ (1 - q) ^ 2 + (p * (1 - q)) ^ 2 = 1 ∧
      (1 + p ^ 2) * (1 - q) = d ∧ d - 1 = q * d ∧ d - 1 ≤ 1.03 * q ∧
      2 * q ≤ p ^ 2 ∧ p ^ 2 ≤ 2 * q + 3.2 * q ^ 2 := by
  have cp : 0 < 1 - q := by linarith
  let p := Real.sqrt (q * (2 - q)) / (1 - q)
  have pos : 0 < q * (2 - q) := mul_pos qp (by linarith)
  have u : (p * (1 - q)) ^ 2 = q * (2 - q) := by
    unfold p
    rw [div_mul_cancel₀ _ cp.ne', Real.sq_sqrt pos.le]
  have e : (1 + p ^ 2) * (1 - q) = 1 / (1 - q) := by
    rw [eq_div_iff cp.ne']
    linarith only [u]
  refine ⟨p, 1 / (1 - q), by unfold p; positivity, by linarith, e, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [sub_le_iff_le_add, div_le_iff₀ cp]
    linarith only [mul_nonneg qp.le (show 0 ≤ 0.03 - 1.03 * q by linarith)]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos cp)
    linarith only [u, mul_nonneg (sq_nonneg q) (show 0 ≤ 3 - 2 * q by linarith)]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos cp)
    linarith only [u, mul_nonneg (sq_nonneg q)
      (show 0 ≤ 0.2 - 4.4 * q + 3.2 * q ^ 2 by nlinarith)]

structure Tilt (M t z : ℝ) where
  q : ℝ
  p : ℝ
  d : ℝ
  h : ℝ
  qp : 0 < q
  ql : q < 1
  pp : 0 < p
  hp : 0 < h
  unit : (1 - q) ^ 2 + (p * (1 - q)) ^ 2 = 1
  spacing : (1 + p ^ 2) * (1 - q) = d
  gap : d - 1 = q * d
  slope : (p + h) * z = q ^ 2
  loss : M * q = 2 + 4.71 * (1 / t) + 3.6 * (1 / t) ^ 2
  low : M * (1 - q) + p ≤ M - (2 + 2.26 * (1 / t))
  pl : 2.4 ≤ p * t
  pu : p * t ≤ 2.75
  hl : 0.4 ≤ h * t
  ku : (p + h) * t ≤ 4.4
  du : (d - 1) * t ≤ 0.32

private theorem scaled {M t q x : ℝ} (big : 12 ≤ t) (xp : 0 < x) (xt : x * t = 1)
    (qp : 0 < q) (eq : M * q = 2 + 4.71 * x + 3.6 * x ^ 2)
    (ml : 2 / 3 * t ^ 2 ≤ M) (mu : M ≤ 0.674 * t ^ 2) :
    2.96 + 6 * x ≤ q * t ^ 2 ∧ q * t ^ 2 ≤ 3 + 7.065 * x + 5.4 * x ^ 2 ∧
    q * t ^ 2 ≤ 3.63 ∧ q ≤ 0.026 := by
  have xl : x ≤ 1 / 12 := by nlinarith
  have lo := mul_le_mul_of_nonneg_right ml qp.le
  have hi := mul_le_mul_of_nonneg_right mu qp.le
  have qu : q * t ^ 2 ≤ 3.63 := by
    linarith only [eq, lo, xl, pow_le_pow_left₀ xp.le xl 2]
  exact ⟨by linarith [sq_nonneg x], by linarith, qu,
    by
      have sz := pow_le_pow_left₀ (by norm_num) big 2
      linarith only [qu, mul_le_mul_of_nonneg_left sz qp.le]⟩

theorem choose {M t z : ℝ} (big : 12 ≤ t) (zl : 2.996 ≤ z * t ^ 3) (zu : z * t ^ 3 ≤ 3.001)
    (ml : 2 / 3 * t ^ 2 ≤ M) (mu : M ≤ 0.674 * t ^ 2) : Nonempty (Tilt M t z) := by
  have tp : 0 < t := by linarith
  have zp : 0 < z := pos_of_mul_pos_left (by linarith : 0 < z * t ^ 3) (by positivity)
  have mp : 0 < M := lt_of_lt_of_le (by positivity) ml
  let x := 1 / t
  have xp : 0 < x := by unfold x; positivity
  have xt : x * t = 1 := one_div_mul_cancel tp.ne'
  have xl : x ≤ 1 / 12 := by nlinarith
  let q := (2 + 4.71 * x + 3.6 * x ^ 2) / M
  have qp : 0 < q := by unfold q; positivity
  have eq : M * q = 2 + 4.71 * x + 3.6 * x ^ 2 := mul_div_cancel₀ _ mp.ne'
  obtain ⟨lo, hi, qu, ql⟩ := scaled big xp xt qp eq ml mu
  obtain ⟨p, d, pp, unit, spacing, gap, du, pl, pu⟩ := second qp ql
  have qt : q * t ≤ 3.63 * x := by
    linarith only [mul_le_mul_of_nonneg_right qu xp.le, congrArg (fun v => q * t * v) xt]
  have pl' : 2.4 ≤ p * t := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    linarith only [lo, xp, mul_le_mul_of_nonneg_right pl (sq_nonneg t)]
  have pu' : p * t ≤ 2.45 + 3.6 * x := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    linarith only [hi, mul_le_mul_of_nonneg_right pu (sq_nonneg t),
      pow_le_pow_left₀ (mul_pos qp tp).le qt 2, mul_le_mul_of_nonneg_left xl xp.le, xp]
  let κ := q ^ 2 / z
  have kp : 0 < κ := by unfold κ; positivity
  have ke : κ * z = q ^ 2 := div_mul_cancel₀ _ zp.ne'
  have ek : (κ * t) * (z * t ^ 3) = (q * t ^ 2) ^ 2 := by
    linarith only [congrArg (fun v => v * t ^ 4) ke]
  have kl : 2.9 + 9 * x ≤ κ * t := by
    linarith only [ek, mul_le_mul_of_nonneg_left zu (mul_pos kp tp).le,
      pow_le_pow_left₀ (by positivity) lo 2, xp, sq_nonneg x]
  have ku : κ * t ≤ 4.4 := by
    linarith only [ek, mul_le_mul_of_nonneg_left zl (mul_pos kp tp).le,
      pow_le_pow_left₀ (by positivity) qu 2]
  have hl : 0.4 ≤ (κ - p) * t := by linarith
  refine ⟨⟨q, p, d, κ - p, qp, by linarith, pp, pos_of_mul_pos_left (by linarith : 0 < (κ - p) * t)
    tp.le, unit, spacing, gap, by linarith, eq,?_, pl', by linarith, hl, by linarith,?_⟩⟩
  · have p' : p ≤ (2.45 + 3.6 * x) * x := by
      linarith only [mul_le_mul_of_nonneg_right pu' xp.le, congrArg (fun a => p * a) xt]
    change M * (1 - q) + p ≤ M - (2 + 2.26 * x)
    linarith only [eq, p']
  · linarith only [mul_le_mul_of_nonneg_right du tp.le, qt, xl]

end SquarePacking.WastedSpace.CompressionAngles.Explicit
