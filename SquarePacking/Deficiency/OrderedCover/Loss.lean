module

public import SquarePacking.Deficiency.OrderedCover.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two coefficients in the row error

Multiply only the excess pitch by the maximum tilt. For the main
part use the two square sums so that the Lipschitz loss stays small. -/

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

theorem mean_sum :
    (∑ i ∈ Finset.range k, |(L.arc W (i + 1)).tilt|) ≤ D.T + D.sumErr := by
  have cmp (i) (hi : i ∈ Finset.range k) : |(L.arc W (i + 1)).tilt| ≤ τ i + L.err W i := by
    have lt := Finset.mem_range.mp hi
    have fit := L.angle_fit W lt (x := τ i) (by
      rw [b.bounds.magnitude i lt, sub_self, abs_zero]
      exact (abs_nonneg _).trans (L.near i lt 0 (Nat.zero_le _)))
    linarith only [(abs_le.mp fit).1]
  exact (Finset.sum_le_sum cmp).trans (by
    rw [Finset.sum_add_distrib]
    exact add_le_add b.bounds.travel b.sum_err)

theorem phase_sum :
    (∑ i ∈ Finset.range k, |(L.arc W (i + 1)).tilt| * (τ i + r i)) ≤
      D.squares + D.Q + D.tilt * D.J := by
  have cmp (i) (hi : i ∈ Finset.range k) :
      |(L.arc W (i + 1)).tilt| * (τ i + r i) ≤
      (L.arc W (i + 1)).tilt ^ 2 + τ i ^ 2 + D.tilt * (r i - τ i) := by
    have lt := Finset.mem_range.mp hi
    have p := mul_le_mul_of_nonneg_right (b.mean lt) (sub_nonneg.mpr (b.bounds.phase i lt))
    have h := sq_nonneg (|(L.arc W (i + 1)).tilt| - τ i)
    rw [sub_sq, sq_abs] at h
    linarith only [p, h]
  have en := (L.energy_bound W).trans b.squares
  rw [energy, Nat.Ico_zero_eq_range] at en
  apply (Finset.sum_le_sum cmp).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add en b.bounds.angles)
    (mul_le_mul_of_nonneg_left b.bounds.pitch b.tilt_nn)

theorem transfer {η B K : ℝ} (nb : 0 ≤ B) (nk : 0 ≤ K) :
    transferLoss (L.arc W) k τ (L.err W) r L.m η B K ≤
      2 * L.m * B * (D.T + D.sumErr) + B * D.sumErr +
        K * (D.squares + D.Q + D.tilt * D.J) + B * η := by
  let A := fun i => |(L.arc W (i + 1)).tilt|
  have eq (i) : 2 * L.m * (A i * B) + cellError (L.arc W) τ (L.err W) r B K i =
      2 * L.m * B * A i + B * L.err W i + K * (A i * (τ i + r i)) := by
    unfold cellError A
    ring
  rw [transferLoss, Nat.Ico_zero_eq_range, Finset.sum_congr rfl (fun i _ => eq i),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b.mean_sum
    (mul_nonneg (mul_nonneg zero_le_two L.margin_nn) nb))
    (mul_le_mul_of_nonneg_left b.sum_err nb))
    (mul_le_mul_of_nonneg_left b.phase_sum nk)) le_rfl

theorem loss {B K : ℝ} (nb : 0 ≤ B) (nk : 0 ≤ K) (γ η : ℝ) :
    L.loss W τ r D.H γ η B K ≤ B * D.uniform γ η + K * D.lipschitz := by
  have bound := b.transfer (η := η) nb nk
  rw [b.margin, Totals.tilt] at bound
  rw [Layout.loss, b.margin, b.columns, Totals.uniform, Totals.lipschitz, Totals.tilt]
  linarith only [bound, mul_le_mul_of_nonneg_left b.squares nk,
    mul_le_mul_of_nonneg_left b.changes nb]

end Controls

end SquarePacking.Deficiency.OrderedCover
