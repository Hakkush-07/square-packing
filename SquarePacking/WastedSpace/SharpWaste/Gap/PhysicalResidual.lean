module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClippedStep
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnFlux
import Mathlib.Tactic.Linarith

/-! # Physical phase error with no exclusion for small or large Jacobians -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

variable {v w : Point → ℝ} {s r : ℝ} {G : TransverseFlow w r}
    {n : ℕ} {L δ σ γ : ℝ} {P : Packing (Fin n) L L}
    {F : TransverseFlow (returnVelocity P δ) s}
    {a b l u c d : ℝ} {X : Set ℝ}

def PhysicalResidual (F : TransverseFlow (returnVelocity P δ) s)
    (G : TransverseFlow w r) (σ γ c d : ℝ) (X : Set ℝ) (E : ℝ → ℝ≥0∞) :=
  ∀ x ∈ X, ∀ q, Prediction P δ σ γ q →
    ‖leafCharacter P G γ d (carryX F G c d x) -
      leafCharacter P G γ c x * gridPhase (physicalTurns F G q c d x)‖ₑ ≤ E x

/-- Keep the smaller of the path residual and the unit-circle bound
on stable labels. On other labels pay the latter via distortion. -/
theorem FlightEstimate.physical (pair : TransversePair F G)
    (anchor : s ∈ Icc l u) (mx : MeasurableSet X)
    (labels : ∀ x ∈ X, crossingLabel G F c x ∈ Icc a b)
    (start : ∀ x ∈ X, G.position x c ∈ Icc l u)
    (stop : ∀ x ∈ X, G.position (carryX F G c d x) d ∈ Icc l u)
    {J : ℝ → ℝ≥0∞} (mj : Measurable J)
    (est : FlightEstimate F σ γ l u (stableLabels F a b l u) J) :
    ∃ E, Measurable E ∧ PhysicalResidual F G σ γ c d X E ∧
      (∫⁻ x in X, E x) ≤ (∫⁻ y, J y) +
        ENNReal.ofReal (6 * windowCost F a b l u (returnVelocity P δ)) := by
  classical
  let Y := crossingLabel G F c
  let S := Y ⁻¹' stableLabels F a b l u
  have my : Measurable Y := (pair.crossing_continuous c).measurable
  have ms : MeasurableSet S := my (measurable_stableLabels F pair.smooth a b l u)
  let E := S.piecewise (fun x => min 2 (J (Y x))) (fun _ => (2 : ℝ≥0∞))
  have cap (x) : E x ≤ 2 := by
    by_cases hx : x ∈ S
    · rw [show E x = min 2 (J (Y x)) by simp [E,hx]]
      exact min_le_left ..
    simp [E,hx]
  have fin (x) := (cap x).trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)
  refine ⟨E,(measurable_const.min (mj.comp my)).piecewise ms measurable_const,?_,?_⟩
  · intro x hx q model
    have two : ‖leafCharacter P G γ d (carryX F G c d x) -
        leafCharacter P G γ c x * gridPhase (physicalTurns F G q c d x)‖ₑ ≤ 2 := by
      rw [← ofReal_norm]
      apply (ENNReal.ofReal_le_ofReal (norm_sub_le ..)).trans
      simp [leafCharacter,norm_flightCharacter,norm_gridPhase]
      norm_num
    by_cases stable : x ∈ S
    · rw [show E x = min 2 (J (Y x)) by simp [E,stable]]
      exact le_min two (est.on_leaves pair stable
        (by rw [leafTime,pair.leaf_inverse]; exact start _ hx) (stop _ hx) model)
    simpa [E,stable] using two
  have fee := return_flux F G pair.smooth pair.normal anchor mx start labels
    (R := fun x => (E x).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun x => (ENNReal.toReal_mono (by norm_num) (cap x)).trans_eq (by norm_num)) mj
    (by
      intro x _ stable
      rw [ENNReal.ofReal_toReal (fin x).ne,show E x = min 2 (J (Y x)) by
        simp [E,show x ∈ S from stable]]
      exact min_le_right ..)
  simp_rw [ENNReal.ofReal_toReal (fin _).ne] at fee
  exact fee.trans (add_le_add (setLIntegral_le_lintegral ..) le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
