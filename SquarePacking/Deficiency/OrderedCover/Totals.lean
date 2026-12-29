module

public import SquarePacking.Deficiency.StripFlow
public import SquarePacking.Deficiency.StripCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar bounds for the weighted column array

Keep both the sum of the errors and the sum of their squares.
Only the second one enters the projection term without a small factor. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open StripCover Ordered

/-- The first six entries are the output bounds from the fixed strip.
H bounds the weight of one row. -/
structure Totals where
  s : ℝ
  Q : ℝ
  T : ℝ
  V : ℝ
  J : ℝ
  W : ℝ
  H : ℝ

namespace Totals

variable (D : Totals)

def tilt := D.H * (9 * D.s)
def sumErr := 2 * (D.V + D.Q) + 2 * D.H * D.T
def sqErr := 8 * (D.V + D.Q) ^ 2 + 8 * D.H ^ 2 * D.Q
def squares := 2 * D.Q + 2 * D.sqErr
def changes := 6 * D.W + D.sumErr

/-- Use twice the numerator once κ is at most a half. -/
def excess (κ : ℝ) :=
  2 * (κ * D.squares + (2 * D.tilt * D.sumErr + D.sqErr) + 224 * D.tilt * D.W)

def price (k : ℕ) (κ t : ℝ) :=
  D.excess κ + D.tilt * D.changes + t * Real.sqrt (k * D.squares)

def uniform (γ η : ℝ) :=
  2 * γ + D.tilt + 2 * D.changes + 2 * (12 * D.s) * (D.T + D.sumErr) + D.sumErr + η

def lipschitz := D.squares / 2 + (D.squares + D.Q + D.tilt * D.J)

end Totals

/-- Numerical information used from a layout and its weights. -/
structure Controls {k h : ℕ} (L : Layout k (h + h)) (τ r : ℕ → ℝ)
    (W : Window (h + h)) (D : Totals) : Prop where
  bounds : ColumnPitch.Bounds L τ r D.Q D.T D.V D.J D.W
  margin : L.m = 12 * D.s
  columns : L.B = 9 * D.s
  height : ∀ x, W.weight x ≤ D.H
  slope : ((h + h : ℕ) : ℝ) * W.rate ≤ 2 * D.H

namespace Controls

variable {k h : ℕ} {L : Layout k (h + h)} {τ r : ℕ → ℝ} {D : Totals}
  {W : Window (h + h)} (b : Controls L τ r W D)

include b

theorem height_nn : 0 ≤ D.H := (W.positive 0).trans (b.height 0)

theorem tilt_nn : 0 ≤ D.tilt := by
  rw [Totals.tilt, ← b.columns]
  exact mul_nonneg b.height_nn L.nn

theorem angle {i : ℕ} (hi : i < k) : 0 ≤ τ i := (b.bounds.magnitude i hi) ▸ abs_nonneg _

theorem mean {i : ℕ} (hi : i < k) : |(L.arc W (i + 1)).tilt| ≤ D.tilt := by
  rw [Totals.tilt, ← b.columns]
  exact L.max_tilt W b.height hi

theorem deviation {i : ℕ} (hi : i < k) : L.err W i ≤ 2 * L.d i + 2 * D.H * τ i := by
  rw [Layout.err, b.bounds.magnitude i hi]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right b.slope (b.angle hi))

theorem sum_err : (∑ i ∈ Finset.range k, L.err W i) ≤ D.sumErr := by
  apply (Finset.sum_le_sum (s := Finset.range k) fun _ hi =>
    b.deviation (Finset.mem_range.mp hi)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left b.bounds.spread zero_le_two)
    (mul_le_mul_of_nonneg_left b.bounds.travel (mul_nonneg zero_le_two b.height_nn))

theorem sq_err : (∑ i ∈ Finset.range k, L.err W i ^ 2) ≤ D.sqErr := by
  have nd (i) (hi : i ∈ Finset.range k) : 0 ≤ L.d i :=
    (abs_nonneg _).trans (L.near i (Finset.mem_range.mp hi) 0 (Nat.zero_le _))
  have spread := (Finset.sum_sq_le_sq_sum_of_nonneg nd).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg nd) b.bounds.spread 2)
  have cmp (i) (hi : i ∈ Finset.range k) :
      L.err W i ^ 2 ≤ 8 * L.d i ^ 2 + 8 * D.H ^ 2 * τ i ^ 2 := by
    have lt := Finset.mem_range.mp hi
    apply (pow_le_pow_left₀ (L.err_nn W lt) (b.deviation lt) 2).trans
    linarith only [sq_nonneg (L.d i - D.H * τ i)]
  apply (Finset.sum_le_sum cmp).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left spread (by norm_num))
    (mul_le_mul_of_nonneg_left b.bounds.angles (by positivity))

end Controls

end SquarePacking.Deficiency.OrderedCover
