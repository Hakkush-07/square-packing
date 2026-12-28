module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EndPullback
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separating first-entry timing from the smooth low phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {n : ℕ} {L δ σ β s r : ℝ} {P : Packing (Fin n) L L}
    {w : Point → ℝ} {G : TransverseFlow w r}
    {F : TransverseFlow (returnVelocity P δ) s}

/-- Use turns R for the high part of the phase. The smooth contribution
only costs its variation across a window. The timing error is measured
on the union X of the original windows, once for each of the two offsets. -/
theorem end_model (pair : TransversePair F G) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ β) (a b : ℝ) {l : ℝ} (pl : 0 < l)
    {R : ℝ → ℝ} (mr : Measurable R)
    {A X Y V : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    (inside : X ⊆ V) (finish : carryX F G a b '' A ⊆ Y)
    {E : ℝ → ℝ≥0∞} (me : Measurable E) (cost : PhysicalResidual F G σ β a b V E) :
    let H := fun z => leafCharacter P G β a z * gridPhase (R z)
    let low := physicalTurns F G (phaseSource P β σ) a b
    let raw := physicalTurns F G (binarySource P β σ) a b
    (∫⁻ x in A, ENNReal.ofReal (pairMean H (offsetPairs l) x)) ≤
      (∫⁻ x in Y, ENNReal.ofReal (pairMean (leafCharacter P G β b) (offsetPairs l) x)) +
      (10 * (∫⁻ x in V, carryDistortion F G a b x) + 2 * ∫⁻ x in V, E x) +
      ENNReal.ofReal (2 * π) * ((∫⁻ x in A, meanTurn low (offsetPairs l) x) +
        2 * ∫⁻ x in X, ENNReal.ofReal |raw x - (R x + low x)|) := by
  intro H low raw
  have cut : σ ≤ π / 8 := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.1,shape.2.2.1,pi_pos]
  have reg : ContDiff ℝ 1 (phaseSource P β σ) := phase_source_regular hl shape.1 cut
  have smooth : Continuous low :=
    continuous_iff_continuousAt.mpr fun z => (pair.physical_derivative reg a b z).continuousAt
  have mh : Measurable H :=
    (leafCharacter_measurable hl G β a).mul (continuous_gridPhase.measurable.comp mr)
  have unit (z) : ‖H z‖ = 1 := by
    unfold H
    rw [norm_mul,norm_gridPhase,mul_one]
    exact norm_flightCharacter ..
  have err : (∫⁻ z in X, ‖leafCharacter P G β b (carryX F G a b z) -
      H z * gridPhase (low z)‖ₑ) ≤ (∫⁻ z in V, E z) +
      ENNReal.ofReal (2 * π) * ∫⁻ z in X, ENNReal.ofReal |raw z - (R z + low z)| := by
    apply le_trans _ (add_le_add (lintegral_mono_set inside) le_rfl)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left me]
    apply setLIntegral_mono' mx
    intro z hz
    let u := leafCharacter P G β a z
    have tri := edist_triangle (leafCharacter P G β b (carryX F G a b z))
      (u * gridPhase (raw z)) (u * gridPhase (R z + low z))
    simp only [eDist_eq_eNorm_sub] at tri
    unfold H
    rw [mul_assoc,← gridPhase_add]
    apply tri.trans
    apply add_le_add (cost z (inside hz) _ (.inr rfl)) _
    rw [← mul_sub,← ofReal_norm,norm_mul,show ‖u‖ = 1 from norm_flightCharacter ..,one_mul]
    exact (ENNReal.ofReal_le_ofReal (norm_gridPhase_sub_le ..)).trans_eq
      (ENNReal.ofReal_mul (by positivity))
  apply (end_pullback pair a b pl (leafCharacter_measurable hl G β b)
    (fun _ => norm_flightCharacter ..) mh unit smooth.measurable ma mx padded finish).trans
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set inside) _))
    (add_le_add (mul_le_mul_right err _) le_rfl)).trans_eq
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
