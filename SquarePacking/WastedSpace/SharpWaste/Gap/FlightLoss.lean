module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated loss from taking the minimum Jacobian
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

/-- Loss when an intermediate area element is replaced by the
minimum for a whole segment. -/
def weightLoss (h u : ℝ) (z : Point) :=
  ENNReal.ofReal (F.jacobian (z.1 + u) z.2) - flightWeight F h z

theorem weight_loss_le (hv : ContDiff ℝ 1 v) (hu : u ∈ uIcc 0 h) (z : Point) :
    weightLoss F h u z ≤
      flightBill F volume (fun p => ENNReal.ofReal |transverseDerivative v p|) h z := by
  have jac (t : ℝ) : 0 ≤ F.jacobian t z.2 := (F.jacobian_pos ..).le
  let f := fun t => transverseDerivative v (F.position t z.2,t) * F.jacobian t z.2
  have cont : Continuous f :=
    ((continuous_transverseDerivative hv).comp
      ((F.continuous_trajectory z.2).prodMk continuous_id)).mul
      ((F.continuous_jacobian hv).comp (continuous_id.prodMk continuous_const))
  unfold weightLoss
  rw [tsub_le_iff_left,← tsub_le_iff_right]
  unfold flightWeight
  apply le_iInf
  intro k
  rw [tsub_le_iff_left,← tsub_le_iff_right,← ENNReal.ofReal_sub _ (jac _)]
  apply (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
  apply (Spans.displacement cont (fun t => F.hasDerivAt_jacobian_time hv t z.2)
    (z.1 + k.val) (z.1 + u)).trans
  have subset {b : ℝ} (hb : b ∈ uIcc 0 h) : z.1 + b ∈ uIcc z.1 (z.1 + h) := by
    rcases mem_uIcc.mp hb with i|i
    · exact mem_uIcc.mpr (.inl ⟨by linarith [i.1],by linarith [i.2]⟩)
    exact mem_uIcc.mpr (.inr ⟨by linarith [i.1],by linarith [i.2]⟩)
  apply le_trans (lintegral_mono_set (uIcc_subset_Icc (subset k.prop) (subset hu)))
  apply le_of_eq
  apply lintegral_congr
  intro t
  dsimp only [f]
  rw [abs_mul,abs_of_pos (F.jacobian_pos t z.2),mul_comm,ENNReal.ofReal_mul (jac _)]

theorem weight_loss (hv : ContDiff ℝ 1 v) (hu : u ∈ uIcc 0 h) :
    (∫⁻ z, weightLoss F h u z) ≤ ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t :=
  (lintegral_mono (weight_loss_le F hv hu)).trans_eq (bill_integral F hv
    (continuous_transverseDerivative hv).abs.measurable.ennreal_ofReal h)

/-- The endpoints lose at most O(|h| E) area, even if the measured
set depends on the particular packing, flight length or sign. -/
theorem flight_loss :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ π / 8 → ∀ (d : TransportDirection) {s h u : ℝ}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
      u ∈ uIcc 0 h → (∫⁻ z, weightLoss F h u z) ≤ ENNReal.ofReal (|h| * (C * P.waste)) := by
  obtain ⟨C,pc,total⟩ := total_flux
  obtain ⟨_,_,smooth⟩ := packing_flow
  refine ⟨C,pc,?_⟩
  intro n L δ P hl hp hs d s h u F hu
  have hv := (smooth _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  rw [ENNReal.ofReal_mul (abs_nonneg h)]
  exact (weight_loss F hv hu).trans (mul_le_mul_right (total P hl hp hs d) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
