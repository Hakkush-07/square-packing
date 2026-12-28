module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing the length of a weighted flight
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

variable {w : ℝ} {g : Point → ℝ≥0∞} {C : ℝ≥0∞}

/-- A buffer of radius w about the terminal time is itself a flight of
length 2w. Use the common midpoint to compare the two weights. -/
theorem flight_buffer (hv : ContDiff ℝ 1 v) (h : ℝ) (nw : 0 ≤ w) (bound : ∀ z, g z ≤ C) :
    (∫⁻ z, g z ∂flightMeasure F h) ≤
      (∫⁻ z, g (z + (w - h, 0)) ∂flightMeasure F (2 * w)) +
      C * ∫⁻ z, weightLoss F (2 * w) w z := by
  have : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have mem : w ∈ uIcc (0 : ℝ) (2 * w) :=
    mem_uIcc.mpr (.inl ⟨nw,by linarith⟩)
  have finite : ∀ᵐ z ∂volume, flightWeight F (2 * w) z < ∞ :=
    ae_of_all _ fun z => lt_of_le_of_lt (weight_le F mem z) ENNReal.ofReal_lt_top
  apply (lintegral_withDensity_le_lintegral_mul volume (weight_measurable F hv h) _).trans
  rw [flightMeasure,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (weight_measurable F hv _) finite,← lintegral_const_mul _ (defect_measurable F hv _ _),
    ← lintegral_add_right _ (g := fun z => C * weightLoss F (2 * w) w z)
      (measurable_const.mul (defect_measurable F hv _ _)),
    ← lintegral_add_right_eq_self (flightWeight F h * g) ((w - h,0) : Point)]
  apply lintegral_mono
  intro z
  let a := z + (w - h,0)
  have le : flightWeight F h a ≤ flightWeight F (2 * w) z + weightLoss F (2 * w) w z := by
    unfold weightLoss
    rw [add_tsub_cancel_of_le (weight_le F mem z)]
    have m := weight_le F (right_mem_uIcc (a := 0) (b := h)) a
    have eq : a.1 + h = z.1 + w := by change z.1 + (w - h) + h = _; ring
    rw [eq,show a.2 = z.2 from add_zero _] at m
    exact m
  apply (mul_le_mul_left le (g a)).trans
  rw [add_mul,mul_comm (weightLoss F (2 * w) w z)]
  exact add_le_add le_rfl (mul_le_mul_left (bound a) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
