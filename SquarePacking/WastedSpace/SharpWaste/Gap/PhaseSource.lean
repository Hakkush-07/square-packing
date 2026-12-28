module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SlopePhase
public import SquarePacking.WastedSpace.SharpWaste.Gap.WholeBand
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripTolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Low and full phase variation from the corresponding slope estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

/-- Take the secant after smoothing the slope. A change of horizontal
coordinate then differentiates only one scalar function of that slope. -/
def phaseSource (P : Packing (Fin n) L L) (γ δ : ℝ) :=
  slopePhase γ ∘ capVelocity P.pinwheelCompletion δ

theorem phase_source_regular (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) :
    ContDiff ℝ 1 (phaseSource P γ δ) :=
  (slope_regular γ).comp ((field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).2.1.of_le
    (by simp))

/-- Regions in the strip and band estimates are in horizontal
coordinates, with the abscissa in the second slot. -/
def phaseVariation (q : Point → ℝ) (Y : Set Point) :=
  ∫⁻ z in Y, ENNReal.ofReal |transverseDerivative q z.swap|

theorem phase_variation {A : ℝ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (slow : ∀ z, |capVelocity P.pinwheelCompletion δ z| ≤ A)
    (γ : ℝ) (Y : Set Point) :
    phaseVariation (phaseSource P γ δ) Y ≤ ENNReal.ofReal (|γ| + A) *
      velocityMass P.pinwheelCompletion (slopeWeight δ) .horizontal Y := by
  let f := capVelocity P.pinwheelCompletion δ
  have diff := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).2.1.differentiable
    (by simp)
  have na : 0 ≤ A := (abs_nonneg _).trans (slow 0)
  unfold phaseVariation velocityMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  let v := f z.swap
  let r := sin γ - v / √(1 + v ^ 2)
  have rate : |r| ≤ |γ| + A := (slope_derivative_le γ v).trans (add_le_add le_rfl (slow _))
  have eq : fderiv ℝ (phaseSource P γ δ) z.swap = r • fderiv ℝ f z.swap :=
    ((slope_derivative γ v).comp_hasFDerivAt z.swap (diff z.swap).hasFDerivAt).fderiv
  dsimp only [transverseDerivative]
  rw [eq,smul_apply,smul_eq_mul,abs_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right rate (abs_nonneg _))

theorem low_phase_size (hl : 0 ≤ L) (hp : 0 < σ) (hs : σ ≤ π / 8) (γ : ℝ) (z : Point) :
    |phaseSource P γ σ z| ≤ (|γ| + 2 * σ) * (2 * σ) := by
  have h := ((field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).2.2 z).2
  exact (slope_size γ _).trans
    (mul_le_mul (add_le_add le_rfl h) h (abs_nonneg _) (by positivity))

end SquarePacking.WastedSpace.SharpWaste.Gap
