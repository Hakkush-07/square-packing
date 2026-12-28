module

public import SquarePacking.WastedSpace.SharpWaste.Gap.NormalCost
public import SquarePacking.WastedSpace.SharpWaste.Gap.LocalWaste
import Mathlib.Tactic.Linarith

/-! # Saturation bounds the variation on regions with zero truncated fields -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

theorem Localizes.zero_cost {v : Point → ℝ} {s C w : ℝ} {d : TransportDirection}
    {F : TransverseFlow v s} {G : Point → ℝ} {ν : Measure Point} {l c : ℝ≥0∞}
    (loc : Localizes d F G ν C) (pw : 0 < w) (size : ν univ ≤ c) (fc : c ≠ ∞)
    (lo : l ≤ ∫⁻ z, flightError d F w G z ∂flightMeasure F w)
    {Y : Set Point} (my : MeasurableSet Y) (zero : ∀ z ∈ Metric.thickening 1 Y, G z = 0) :
    ENNReal.ofReal w * ν Y ≤ ENNReal.ofReal w * c - l := by
  have away := (loc.2.2 w).1.2 Y my zero
  rw [abs_of_pos pw] at away
  have fin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w)) fc
  have le : ENNReal.ofReal w * ν Y + l ≤ ENNReal.ofReal w * c := by
    apply (add_le_add le_rfl (lo.trans away)).trans
    rw [← mul_add,measure_add_measure_compl my]
    exact mul_le_mul_right size _
  apply ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin
    (le_trans le_add_self le))
  exact le.trans (le_tsub_add ..)

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η ε ζ w : ℝ} {j : Bool} {ν μ : Measure Point}

/-- Unlike the general oscillation estimate, the enlargement here is
independent of the displacement w. No endpoint atoms are discarded. -/
theorem FieldPair.zero_cost (pair : FieldPair f R j p q S η ν μ) (pw : 0 < w)
    (lo : longFloor p q x w S η ε ≤ longDifference f R j p q w)
    (hi : restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    {Y : Set Point} (my : MeasurableSet Y)
    (zero : ∀ z ∈ Metric.thickening 1 Y,
      longField f R j p (q * (1 / x ^ 6)) (1 / x ^ 7) z = 0 ∧
      restartField (windows f) R (long f) (axis j) p (q * (1 / x ^ 6)) z = 0) :
    ENNReal.ofReal w * (ν Y + μ Y) ≤ fieldLoss x p q w S η ε ζ := by
  obtain ⟨cap₁,cap₂,left,right⟩ := pair
  rw [mul_add]
  exact add_le_add (left.zero_cost pw cap₁ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) lo my (fun z h => (zero z h).1))
    (right.zero_cost pw cap₂ ENNReal.ofReal_ne_top hi my (fun z h => (zero z h).2))

end SquarePacking.WastedSpace.SharpWaste.Gap
