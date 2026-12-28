module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pay for consecutive junctions on disjoint intervals

Charge a center at x to the next ρ/2 units of the seed section.
Those intervals have disjoint interiors even if the local boxes
used for the geometric estimates overlap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {H : ℝ → ℝ} {a r ρ A x y : ℝ}

structure SectionFee (H : ℝ → ℝ) (a r ρ A : ℝ) : Prop where
  cont : Continuous H
  nn : ∀ x, 0 ≤ H x
  pos : 0 < ρ
  narrow : ρ ≤ 1 / 10
  small : A < ρ ^ 3 / 1024
  mass : (∫ x in Icc a (r + 1), H x) ≤ A

def fee (H : ℝ → ℝ) (ρ x : ℝ) := (∫ u in Icc x (x + ρ / 2), H u) / (ρ / 2)

def spent (H : ℝ → ℝ) (a ρ A x : ℝ) :=
  4 * A / ρ ^ 2 + 48 / ρ ^ 2 * ∫ u in Icc a x, H u

theorem fee_dominates (hc : Continuous H) (pr : 0 < ρ)
    {v : ℝ} (low : ∀ u ∈ Icc x (x + ρ / 2), v ≤ H u) : v ≤ fee H ρ x := by
  rw [fee, le_div_iff₀ (half_pos pr)]
  have h := setIntegral_mono_on (μ := volume) (integrableOn_const (C := v) measure_Icc_lt_top.ne)
    hc.integrableOn_Icc measurableSet_Icc low
  rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left (by linarith),
    smul_eq_mul, mul_comm] at h
  exact h

namespace SectionFee

variable (D : SectionFee H a r ρ A)
include D

theorem cost_le (left : a ≤ x) (right : y ≤ r + 1) : (∫ u in Icc x y, H u) ≤ A :=
  (setIntegral_mono_set D.cont.integrableOn_Icc (ae_of_all _ D.nn)
    (Filter.Eventually.of_forall (Icc_subset_Icc left right))).trans D.mass

theorem fee_le (hx : x ∈ Icc a r) : fee H ρ x ≤ A / (ρ / 2) :=
  div_le_div_of_nonneg_right (D.cost_le hx.1 (by linarith [D.narrow, hx.2])) (half_pos D.pos).le

theorem fee_small (hx : x ∈ Icc a r) : fee H ρ x < ρ ^ 2 / 256 := by
  apply (D.fee_le hx).trans_lt
  rw [div_lt_iff₀ (half_pos D.pos)]
  linarith [D.small, pow_pos D.pos 3]

theorem spent_max : 52 * A / ρ ^ 2 ≤ ρ / 2 := by
  rw [div_le_iff₀ (pow_pos D.pos 2)]
  linarith [D.small, pow_pos D.pos 3]

theorem spent_le (hx : x ∈ Icc a (r + 1)) : spent H a ρ A x ≤ 52 * A / ρ ^ 2 := by
  have h := D.cost_le (le_refl a) hx.2
  unfold spent
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 48 / ρ ^ 2))).trans_eq (by ring)

theorem pay (left : a ≤ x) (advance : x + ρ / 2 ≤ y) :
    24 * fee H ρ x / ρ ≤ spent H a ρ A y - spent H a ρ A x := by
  have pr := D.pos
  have xy : x ≤ y := by linarith
  have part : (∫ u in Icc x (x + ρ / 2), H u) ≤ ∫ u in Icc x y, H u :=
    setIntegral_mono_set D.cont.integrableOn_Icc (ae_of_all _ D.nn)
      (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl advance))
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (D.cont.intervalIntegrable (μ := volume) a x) (D.cont.intervalIntegrable x y)
  rw [intervalIntegral.integral_of_le left, intervalIntegral.integral_of_le xy,
    intervalIntegral.integral_of_le (left.trans xy)] at eq
  simp only [← integral_Icc_eq_integral_Ioc] at eq
  unfold spent fee
  rw [← eq]
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right part (by positivity : 0 ≤ ρ / 2)) (by norm_num : (0:ℝ) ≤ 24))
    pr.le) (by ring_nf; exact le_rfl)

end SectionFee

end SquarePacking.WastedSpace.SharpWaste.Charging
