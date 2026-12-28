module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridTravel
public import SquarePacking.WastedSpace.SharpWaste.Gap.ClippedStep
public import SquarePacking.WastedSpace.SharpWaste.Gap.SourceEstimates
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From affine locking on a curved section to pair distances -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {n : ℕ} {L δ σ γ r l : ℝ} {P : Packing (Fin n) L L}

/-- In the high frame the horizontal part of the phase cancels exactly. -/
theorem flight_affine (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    {z : Point} (inside : z ∈ rect L L) (w : ℂ) :
    ‖flightCharacter P γ z - w * gridPhase ((1 - cos γ) * z.2)‖ =
      affineError P.tile (highFrame γ) w z := by
  have shift : w * gridPhase ((1 - cos γ) * z.2) =
      affinePhase (highFrame γ) w z * gridPhase (-(sin γ * z.1)) := by
    rw [offset_phase,mul_comm (gridPhase _) w,mul_assoc,← gridPhase_add,frameOffset]
    congr 2
    ring
  rw [flightCharacter_on_board shape hl hs inside,shift,← sub_mul,norm_mul,norm_gridPhase,mul_one]
  rfl

variable (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (capVelocity P.pinwheelCompletion δ)) r)

/-- The vertical part costs two small factors from the frame and one
from the slope of the observed section. -/
theorem leaf_turn (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (pl : 0 < l) (a x : ℝ) :
    meanTurn (fun t => (1 - cos γ) * G.position t a) (offsetPairs l) x ≤
      ENNReal.ofReal (2 * |γ| ^ 3 * l) := by
  let := pair_probability pl
  have slow (z) : |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |γ| :=
    shape.slow hl hs δ (.inl rfl) z.swap
  have nc := sub_nonneg.mpr (cos_le_one γ)
  have price : 1 - cos γ ≤ |γ| ^ 2 / 2 := by
    rw [sq_abs]
    linarith only [one_sub_sq_div_two_le_cos (x := γ)]
  unfold meanTurn
  have mass : (∫⁻ _ : Point, ENNReal.ofReal (2 * |γ| ^ 3 * l) ∂offsetPairs l) =
      ENNReal.ofReal (2 * |γ| ^ 3 * l) := by simp
  apply le_trans _ mass.le
  apply lintegral_mono_ae
  filter_upwards [offset_support pl] with z hz
  obtain ⟨⟨p,q⟩,⟨u,v⟩⟩ := hz
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_sub,abs_mul,abs_of_nonneg nc]
  have shift := (CoverGrid.travel G (by positivity) slow (x + z.2) (x + z.1) a).trans
    (mul_le_mul_of_nonneg_left (show |x + z.1 - (x + z.2)| ≤ l from
      abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity))
  exact (mul_le_mul price shift (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem pairMean_two {D : ℝ → ℂ} (unit : ∀ t, ‖D t‖ = 1)
    (μ : Measure Point) [IsProbabilityMeasure μ] (x : ℝ) :
    pairMean D μ x ≤ 2 := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (μ := μ) (C := 2) ?_).trans_eq (by simp)
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [unit,unit]; norm_num)

/-- One physical trace controls the whole pair mean, even before
clipping. Each point of the padded region is used at most twice in
the integrated estimate, regardless of the number of windows. -/
theorem leaf_pair_trace (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L)
    (hs : δ ≤ slopeCutoffAngle) (pl : 0 < l) (a : ℝ)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    (inside : ∀ t ∈ X, onLeaf G a t ∈ rect L L) {w : ℂ} (unit : ‖w‖ = 1) :
    (∫⁻ x in A, ENNReal.ofReal (pairMean (leafCharacter P G γ a) (offsetPairs l) x)) ≤
      2 * (∫⁻ t in X, ENNReal.ofReal (affineError P.tile (highFrame γ) w (onLeaf G a t))) +
        ENNReal.ofReal (4 * π * |γ| ^ 3 * l) * volume A := by
  let := pair_probability pl
  let Q := fun t => (1 - cos γ) * G.position t a
  let E := fun t => ENNReal.ofReal (affineError P.tile (highFrame γ) w (onLeaf G a t))
  have me : Measurable E := ((measurable_affineError P.disjoint _ _).comp
    (measurable_id'.prodMk (G.continuous_trajectory a).measurable)).ennreal_ofReal
  have ud (t) : ‖leafCharacter P G γ a t‖ = 1 := norm_flightCharacter ..
  have pay := clipped_residual (H := fun _ => w) (Q := Q) pl 2
    (leafCharacter_measurable hl G γ a) ud measurable_const (fun _ => unit)
    me ma mx padded (fun t ht => by
      rw [← ofReal_norm]
      exact le_of_eq (congrArg ENNReal.ofReal (flight_affine shape hl hs (inside t ht) w)))
  have zero (x) : clippedMean (fun _ => w) (offsetPairs l) 2 x = 0 := by
    simp [clippedMean,pairMean]
  simp_rw [zero,sub_zero,abs_of_nonneg (clippedMean_bounds _ _ (by norm_num : (0 : ℝ) ≤ 2) _).1,
    clippedMean,min_eq_right (pairMean_two ud _ _)] at pay
  apply pay.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_right (show (∫⁻ x in A, meanTurn Q (offsetPairs l) x) ≤
    ∫⁻ _ in A, ENNReal.ofReal (2 * |γ| ^ 3 * l) from
      lintegral_mono (leaf_turn G shape hl hs pl a)) _).trans_eq
  rw [setLIntegral_const,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
