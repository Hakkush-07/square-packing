module

public import SquarePacking.Deficiency.OrderedCover.Totals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the price from the scalar estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open StripCover Ordered

namespace Controls

variable {k h : ℕ} {L : Layout k (h + h)} {τ r : ℕ → ℝ} {D : Totals}
  {W : Window (h + h)} (b : Controls L τ r W D)

include b

theorem squares : L.squares W ≤ D.squares := by
  have cmp (i) (hi : i ∈ Finset.range k) :
      (|L.F.b (i + 1)| + L.err W i) ^ 2 ≤ 2 * τ i ^ 2 + 2 * L.err W i ^ 2 := by
    rw [b.bounds.magnitude i (Finset.mem_range.mp hi)]
    linarith only [sq_nonneg (τ i - L.err W i)]
  apply (Finset.sum_le_sum cmp).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left b.bounds.angles zero_le_two)
    (mul_le_mul_of_nonneg_left b.sq_err zero_le_two)

theorem changes : L.changes W ≤ D.changes := by
  have cost := b.bounds.faces
  rw [Finset.sum_range_succ'] at cost
  rw [Layout.changes, Finset.sum_add_distrib, ← Finset.mul_sum, Totals.changes]
  exact add_le_add (by linarith only [L.F.pos 0, cost]) b.sum_err

theorem projection :
    (∑ i ∈ Finset.range k, L.err W i * (2 * (D.H * L.B) + L.err W i)) ≤
      2 * D.tilt * D.sumErr + D.sqErr := by
  rw [b.columns]
  change (∑ i ∈ Finset.range k, L.err W i * (2 * D.tilt + L.err W i)) ≤ _
  simp_rw [mul_add, ← sq, mul_comm (L.err W _) (2 * D.tilt)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left b.sum_err (mul_nonneg zero_le_two b.tilt_nn))
    b.sq_err

theorem excess {κ : ℝ} (nk : 0 ≤ κ) (sm : κ ≤ 1 / 2) :
    L.excess W D.H κ ≤ D.excess κ := by
  have ns : 0 ≤ L.squares W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ni : 0 ≤ D.sumErr :=
    (Finset.sum_nonneg fun _ hi => L.err_nn W (Finset.mem_range.mp hi)).trans b.sum_err
  have ne : 0 ≤ D.sqErr := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans b.sq_err
  have nw : 0 ≤ D.W := (Finset.sum_nonneg fun i _ => (L.F.pos i).le).trans b.bounds.faces
  have nt := b.tilt_nn
  have ns' := ns.trans b.squares
  have nn : 0 ≤ D.excess κ := by unfold Totals.excess; positivity
  rw [Layout.excess, div_le_iff₀ (by linarith : 0 < 1 - κ)]
  have face : 224 * (D.H * L.B) * (∑ i ∈ Finset.range (k + 1), L.F.ε i) ≤
      224 * D.tilt * D.W := by
    rw [b.columns]
    exact mul_le_mul_of_nonneg_left b.bounds.faces (mul_nonneg (by norm_num) nt)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b.squares nk)
    b.projection) face).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - κ) nn)
  unfold Totals.excess
  exact le_of_eq (by ring)

theorem price {κ t : ℝ} (nk : 0 ≤ κ) (sm : κ ≤ 1 / 2) (nt : 0 ≤ t) :
    L.excess W D.H κ + D.H * L.B * L.changes W + t * Real.sqrt (k * L.squares W) ≤
      D.price k κ t := by
  rw [b.columns]
  exact add_le_add (add_le_add (b.excess nk sm)
    (mul_le_mul_of_nonneg_left b.changes b.tilt_nn))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left b.squares (Nat.cast_nonneg _))) nt)

end Controls

end SquarePacking.Deficiency.OrderedCover
