module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing variation of the restarted fields
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w z : ℝ}
variable {η S ζ : ℝ}

/-- Local form of the transverse estimate. The loss is independent of
the observation region and of the chosen constant on that region. -/
theorem FieldControl.restart_local (fields : FieldControl f R j p q S η)
    (pw : 0 < w) (lower : restartFloor p q x w S η ζ ≤ restartDifference f R j p q w) :
    let b := q * (1 / x ^ 6)
    let G := restartField (windows f) R (long f) (axis j) p b
    let U := ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * b))
    ∃ ν : Measure Point, ν univ ≤ U ∧ Localizes (axis j) (f j).flow G ν (p - 2 * b) ∧
      ∀ A : Set Point, MeasurableSet A → ∀ base : ℝ,
        ENNReal.ofReal w * ν A ≤
          2 * (∫⁻ z in Metric.cthickening w A, ENNReal.ofReal |G z - base|) +
          ENNReal.ofReal ((48 * ζ * (S + 1) + 217 * η) * ((p - 2 * b) * w * x ^ 24)) := by
  intro b G U
  obtain ⟨_,ν,_,size,_,loc⟩ := fields
  refine ⟨ν,size,loc,?_⟩
  have test := (loc.2.2 w).2
  rw [abs_of_pos pw] at test
  apply test
  apply (mul_le_mul_right size (ENNReal.ofReal w)).trans
  apply le_trans _ (add_le_add lower le_rfl)
  unfold restartFloor
  rw [← ENNReal.ofReal_mul pw.le]
  apply le_trans _ (ENNReal.ofReal_add_le ..)
  apply ENNReal.ofReal_le_ofReal
  unfold b
  exact le_of_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
