module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseSign
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of the low and full sources in the sampled bands and strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

theorem PhaseAngles.single (shape : PhaseAngles P δ σ γ) :
    SingleHigh P.pinwheelCompletion δ (σ / 2) |γ| := by
  refine ⟨by linarith [shape.1,shape.2.1,shape.2.2.1],by linarith [shape.1,shape.2.1],?_⟩
  rintro (i|i)
  · rcases shape.2.2.2 i with low|high
    · exact .inl low
    right
    change (P.tile i).inclination = _
    rw [← UnitSquare.abs_signedAngle,high]
  left
  rw [show (P.pinwheelCompletion (.inr i)).inclination = 0 from
    gridSquare_inclination (i.1.gridIndex i.2)]
  exact (half_pos shape.1).le

theorem PhaseAngles.slow (shape : PhaseAngles P δ σ γ)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (d : ℝ) (either : d = δ ∨ d = σ) (z : Point) :
    |capVelocity P.pinwheelCompletion d z| ≤ 4 * |γ| := by
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have pp := shape.1.trans_le shape.2.1
  have hp := pp.trans_le shape.single.1
  rcases either with rfl|rfl
  · simpa only [TransportDirection.sectionVelocity,abs_neg] using
      single_velocity hl hp cap pp shape.single .vertical z
  have small := shape.2.1.trans (shape.single.1.trans cap)
  exact ((field_regular (P.pinwheelCompletion_disjoint hl hl) shape.1 small).2.2 z).2.trans
    (by linarith [shape.2.1])

theorem PhaseAngles.variation {ε c : ℝ} (shape : PhaseAngles P δ σ γ)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (pe : 0 ≤ ε)
    (bound : |γ| * x ^ 6 ≤ 2 * c)
    {d : ℝ} (either : d = δ ∨ d = σ) {Y : Set Point}
    (cheap : velocityMass P.pinwheelCompletion (slopeWeight d) .horizontal Y ≤
      ENNReal.ofReal (ε * x ^ 18)) :
    phaseVariation (phaseSource P γ d) Y ≤ ENNReal.ofReal (10 * c * ε * x ^ 12) := by
  have h : σ ≤ d ∧ d ≤ δ := by
    have lo := shape.2.1.trans shape.single.1
    rcases either with rfl|rfl <;> simp [lo]
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  apply (phase_variation hl (shape.1.trans_le h.1) (h.2.trans cap)
    (shape.slow hl hs d either) γ Y).trans
  apply (mul_le_mul_right cheap _).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ ε * x ^ 12 by positivity)])

theorem PhaseAngles.low_size {c : ℝ} (shape : PhaseAngles P δ (4 * a / x ^ 12) γ)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (pa : 0 < a) (px : 0 < x)
    (bound : |γ| * x ^ 6 ≤ 2 * c) (z : Point) :
    |phaseSource P γ (4 * a / x ^ 12) z| ≤ 48 * c * a / x ^ 18 := by
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have small := shape.2.1.trans (shape.single.1.trans cap)
  have f : |γ| + 2 * (4 * a / x ^ 12) ≤ 3 * |γ| := by linarith only [shape.2.1]
  apply (low_phase_size hl shape.1 small γ z).trans
  apply (mul_le_mul_of_nonneg_right f (by positivity)).trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 24 * a * (|γ| * x ^ 6) := by field_simp; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left bound pa.le]

end SquarePacking.WastedSpace.SharpWaste.Gap
