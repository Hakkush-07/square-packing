module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two phase predictions for a flight and their common path error -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

/-- On a missed strip use the full smooth source. On ordinary strips
separate the raw high indicator so its history can be substituted. -/
def binarySource (P : Packing (Fin n) L L) (γ σ : ℝ) (z : Point) :=
  phaseSource P γ σ z + (1 - cos γ) * high P .vertical |γ| z

def Prediction (P : Packing (Fin n) L L) (δ σ γ : ℝ) (q : Point → ℝ) :=
  q = phaseSource P γ δ ∨ q = binarySource P γ σ

theorem Prediction.error {q : Point → ℝ} (model : Prediction P δ σ γ q)
    (z : Point) : |actualSource P γ δ z - q z| ≤ sourceError P δ σ γ z := by
  rcases model with rfl|rfl
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact abs_sub_le _ (phaseSource P γ δ z) _

theorem actualSource_continuous (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) :
    Continuous (actualSource P γ δ) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  exact (continuous_const.mul (field_regular hd hp cap).2.1.continuous).sub
    (window_source_regular hd hp hs .vertical).1.continuous

theorem Prediction.measurable {q : Point → ℝ} (model : Prediction P δ σ γ q)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ γ) : Measurable q := by
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have sub := shape.2.1.trans (shape.single.1.trans cap)
  rcases model with rfl|rfl
  · exact (phase_source_regular hl hp cap).continuous.measurable
  exact (phase_source_regular (P := P) (γ := γ) hl shape.1 sub).continuous.measurable.add
    (measurable_const.mul (high_measurable P .vertical |γ|))

variable {s : ℝ} {q : Point → ℝ}

/-- The correction stays integrable even where the raw indicator
changes discontinuously. -/
theorem Prediction.turn_error (model : Prediction P δ σ γ q)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (F : TransverseFlow (returnVelocity P δ) s) (y a b : ℝ) :
    ENNReal.ofReal |flightTurns F (actualSource P γ δ) y a b - flightTurns F q y a b| ≤
      ∫⁻ t in uIoc a b, ENNReal.ofReal (sourceError P δ σ γ (F.sectionPath y t)) := by
  let f := fun t => actualSource P γ δ (F.sectionPath y t)
  let g := fun t => q (F.sectionPath y t)
  have cf : Continuous f :=
    (actualSource_continuous hl hp hs).comp (F.continuous_sectionPath y)
  have mg : Measurable g :=
    (model.measurable hl hp hs shape).comp (F.continuous_sectionPath y).measurable
  have main := cf.intervalIntegrable (μ := volume) a b
  have diff : IntervalIntegrable (fun t => f t - g t) volume a b := by
    rw [intervalIntegrable_iff]
    apply (integrableOn_const (C := (12 : ℝ)) measure_Ioc_lt_top.ne).mono'
      (cf.measurable.sub mg).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact (model.error _).trans (sourceError_bound hl hp hs shape _)
  have ig : IntervalIntegrable g volume a b := by
    simpa only [sub_sub_cancel] using main.sub diff
  unfold flightTurns
  rw [← intervalIntegral.integral_sub main ig,← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  exact lintegral_mono fun t => by
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (model.error _)

theorem Prediction.character_error (model : Prediction P δ σ γ q)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (F : TransverseFlow (returnVelocity P δ) s) (y a b : ℝ) :
    let H := correctedPhase F P.pinwheelCompletion .vertical
      (windowSource P.pinwheelCompletion δ .vertical) y
    let C := fun t => flightCharacter P γ (F.sectionPath y t)
    ‖C b - C a * gridPhase (flightTurns F q y a b)‖ₑ ≤ ‖H b - H a‖ₑ +
      ENNReal.ofReal (2 * π) *
        ∫⁻ t in uIoc a b, ENNReal.ofReal (sourceError P δ σ γ (F.sectionPath y t)) := by
  intro H C
  let u := flightTurns F (actualSource P γ δ) y a b
  let v := flightTurns F q y a b
  have tri := edist_triangle (C b) (C a * gridPhase u) (C a * gridPhase v)
  simp only [eDist_eq_eNorm_sub] at tri
  apply tri.trans
  apply add_le_add (flightCharacter_residual hl hp hs F γ y a b).le
  rw [← mul_sub,← ofReal_norm,norm_mul,show ‖C a‖ = 1 from norm_flightCharacter ..,one_mul]
  apply (ENNReal.ofReal_le_ofReal (norm_gridPhase_sub_le u v)).trans
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (model.turn_error shape hl hp hs F y a b) _

end SquarePacking.WastedSpace.SharpWaste.Gap
