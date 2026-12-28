module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceCover
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace estimates for unclipped pair means on covered windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J₀ A₀ ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J₀ A₀ ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

/-- The slope error for a whole family is cubic once the board is
large relative to the normalized width of the family. -/
theorem trace_slope {β w C : ℝ} {V : ℝ≥0∞} (px : 0 < x) (pa : 0 < a)
    (nw : 0 ≤ w) (nc : 0 ≤ C) (tilt : |β| * x ^ 6 ≤ 2 * √(2 * a))
    (small : 4 * |β| ≤ 1 / x ^ 2) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (large : 16 * π * C ≤ b * x ^ 2) (width : V ≤ ENNReal.ofReal (C * x ^ 24)) :
    ENNReal.ofReal (4 * π * |β| ^ 3 * w) * V ≤ ENNReal.ofReal (b ^ 3 * x ^ 24) := by
  have sq : |β| ^ 2 * x ^ 12 ≤ 8 * a := by
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,sq_sqrt (by positivity : 0 ≤ 2 * a)]
  have weight : |β| ^ 2 * w ≤ 16 * b ^ 2 := by
    apply (mul_le_mul_of_nonneg_left window (sq_nonneg _)).trans
    rw [← mul_div_assoc,div_le_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg b)]
  have price : 4 * π * |β| ^ 3 * w * C ≤ b ^ 3 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos px)
    have rate := (le_div_iff₀ (sq_pos_of_pos px)).mp small
    have bound := mul_le_mul rate weight (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ π * C),
      mul_le_mul_of_nonneg_left large (sq_nonneg b)]
  apply (mul_le_mul_right width _).trans
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right price (by positivity))

/-- The physical trace is needed only on the padded masks X. A cover
can split one return interval across several boxes. -/
theorem trace_budget {ι : Type*} {β w C : ℝ}
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (px : 0 < x) (pa : 0 < a) (pb : 0 < b) (pw : 0 < w) (nc : 0 ≤ C)
    (tilt : |β| * x ^ 6 ≤ 2 * √(2 * a)) (small : 4 * |β| ≤ 1 / x ^ 2)
    (window : w ≤ 2 * b ^ 2 * x ^ 12 / a) (large : 16 * π * C ≤ b * x ^ 2)
    (I : Finset ℕ) (T : ℕ → Set ℝ)
    {J : Finset ι} {step : ι → ℕ} {A X : ι → Set ℝ} {phase : ι → ℂ}
    (maps : MapsTo step (J : Set ι) (I : Set ℕ))
    (cover : ∀ i ∈ I, ∀ z ∈ T i, ∃ j ∈ J, step j = i ∧ z ∈ A j)
    (ma : ∀ j ∈ J, MeasurableSet (A j)) (mx : ∀ j ∈ J, MeasurableSet (X j))
    (padded : ∀ j ∈ J, ∀ z ∈ A j, ∀ t ∈ Icc 0 w, z + t ∈ X j)
    (inside : ∀ j ∈ J, ∀ t ∈ X j,
      onLeaf (f false).flow (Msh.labelsAt (step j)) t ∈ rect L L)
    (unit : ∀ j ∈ J, ‖phase j‖ = 1)
    (width : (∑ j ∈ J, volume (A j)) ≤ ENNReal.ofReal (C * x ^ 24))
    (price : (∑ j ∈ J, ∫ t in X j, affineError P.tile (highFrame β) (phase j)
      (onLeaf (f false).flow (Msh.labelsAt (step j)) t)) ≤ b ^ 3 * x ^ 24) :
    (∑ i ∈ I, ∫⁻ z in T i, ENNReal.ofReal (pairMean (Msh.character β i) (offsetPairs w) z)) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  have cost := pair_trace_cover (f false).flow shape hl hs pw I Msh.labelsAt
    T maps cover ma mx padded inside unit price
  refine (cost.trans (add_le_add le_rfl
    (trace_slope px pa pw.le nc tilt small window large width))).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
