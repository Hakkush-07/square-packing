module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseBand
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnPhase
public import SquarePacking.WastedSpace.SharpWaste.PackingResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The high-frame character along the vertical packing flow -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

def flightCharacter (P : Packing (Fin n) L L) (γ : ℝ) (z : Point) :=
  TransportDirection.vertical.phase P.pinwheelCompletion z * gridPhase (-(sin γ * z.1))

theorem norm_flightCharacter (P : Packing (Fin n) L L) (γ : ℝ) (z : Point) :
    ‖flightCharacter P γ z‖ = 1 := by
  simp only [flightCharacter,TransportDirection.phase,norm_mul,norm_gridPhase,one_mul]

theorem measurable_flightCharacter (hl : 0 ≤ L) (γ : ℝ) :
    Measurable (flightCharacter P γ) :=
  (TransportDirection.vertical.measurable_phase _ (P.pinwheelCompletion_disjoint hl hl)).mul
    (continuous_gridPhase.measurable.comp (measurable_const.mul measurable_fst).neg)

theorem flightCharacter_on_board (shape : PhaseAngles P δ σ γ)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) {z : Point} (inside : z ∈ rect L L) :
    flightCharacter P γ z = verticalCharacter P.tile z * gridPhase (-(sin γ * z.1)) := by
  have low (i : Fin n) : (P.tile i).inclination ≤ slopeCutoffAngle :=
    (shape.small i).trans (by linarith [shape.1,shape.2.1,shape.2.2.1])
  unfold flightCharacter
  have eq : TransportDirection.vertical.phase P.tile z = verticalCharacter P.tile z :=
    phase_agreement P.disjoint (fun i _ => low i)
  rw [← eq]
  congr 1
  by_cases hit : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i,hi⟩ := hit
    have mem : z ∈ (TransportDirection.vertical.sectionTile (P.tile i)).openTile := by
      rw [TransportDirection.openTile_sectionTile]
      exact hi
    rw [TransportDirection.phase_on_interior _ _ (P.pinwheelCompletion_disjoint hl hl)
        (i := .inl i) mem,
      TransportDirection.phase_on_interior _ _ P.disjoint mem]
    rfl
  push Not at hit
  rw [TransportDirection.phase_outside,TransportDirection.phase_outside]
  · intro i
    rw [TransportDirection.openTile_sectionTile]
    exact hit i
  rintro (i|i) <;> rw [TransportDirection.openTile_sectionTile]
  · exact hit i
  exact fun h => disjoint_left.mp (i.1.openTile_disjoint_rect L L i.2) h inside

variable {s : ℝ}

def flightTurns {v : Point → ℝ} (F : TransverseFlow v s) (q : Point → ℝ) (y a b : ℝ) :=
  ∫ t in a..b, q (F.sectionPath y t)

/-- The character removes the abscissa term exactly. The remaining
distance is the residual already estimated by the packing flow. -/
theorem flightCharacter_residual (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (F : TransverseFlow (returnVelocity P δ) s) (γ y a b : ℝ) :
    let H := correctedPhase F P.pinwheelCompletion .vertical
      (windowSource P.pinwheelCompletion δ .vertical) y
    let C := fun t => flightCharacter P γ (F.sectionPath y t)
    ‖C b - C a * gridPhase (flightTurns F (actualSource P γ δ) y a b)‖ₑ =
      ‖H b - H a‖ₑ := by
  intro H C
  let w := windowSource P.pinwheelCompletion δ .vertical
  let x := fun t => sin γ * (F.sectionPath y t).1
  let W := fun t => flightTurns F w y s t
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have cw : Continuous (fun t => w (F.sectionPath y t)) :=
    (window_source_regular hd hp hs .vertical).1.continuous.comp (F.continuous_sectionPath y)
  let v := fun t => sin γ * capVelocity P.pinwheelCompletion δ (F.sectionPath y t)
  have cv : Continuous v := continuous_const.mul
    ((field_regular hd hp cap).2.1.continuous.comp (F.continuous_sectionPath y))
  have der (t) : HasDerivAt (fun u => -x u) (v t) t := by
    have h := ((F.velocity t y).const_mul (sin γ)).neg
    simp only [returnVelocity,TransportDirection.sectionVelocity,mul_neg,neg_neg] at h
    exact h
  have turns : flightTurns F (actualSource P γ δ) y a b = x a - x b + W a - W b := by
    change (∫ t in a..b, v t - w (F.sectionPath y t)) = _
    rw [intervalIntegral.integral_sub (cv.intervalIntegrable a b) (cw.intervalIntegrable a b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (cv.intervalIntegrable a b)]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (cw.intervalIntegrable (μ := volume) s a) (cw.intervalIntegrable a b)
    unfold W flightTurns
    linarith only [h]
  have eq (t : ℝ) : C t * gridPhase (x t + W t) = H t := by
    unfold C flightCharacter
    rw [mul_assoc,← gridPhase_add,show -(sin γ * (F.sectionPath y t).1) +
      (x t + W t) = W t by unfold x; ring]
    rfl
  rw [turns,← ofReal_norm,← mul_one ‖_ - _‖,← norm_gridPhase (x b + W b),← norm_mul,
    sub_mul,eq b,mul_assoc,← gridPhase_add,
    show x a - x b + W a - W b + (x b + W b) = x a + W a by ring,eq a,ofReal_norm]

end SquarePacking.WastedSpace.SharpWaste.Gap
