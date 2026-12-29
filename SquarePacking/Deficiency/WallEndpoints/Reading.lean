module

public import SquarePacking.Deficiency.WallEndpoints.Error
public import SquarePacking.Deficiency.PhysicalWindows.Sampling
public import SquarePacking.WastedSpace.SharpWaste.Spans.CompareLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The slope and mean at a physical endpoint

Work in section coordinates. The turned packing reverses the sign of the
reading on horizontal steps. The magnitude and tilt penalty use both
components of the smoothed field throughout. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Spans

variable {n : ℕ} {L δ U e α k D m B N : ℝ} {w : ℝ → ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection} {z : Point}

theorem reading_error (fit : TraceFit P d δ (3 * U) α e z)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pu : 0 < U) (hd : 0 ≤ D) (len : D ≤ U)
    (pb : 0 < B) (pe : 0 < e) (pa : 0 < α) (mass : U / 2 ≤ m)
    (W : Kernel w D m (B / U) N) (small : 2 * Real.pi * k * e * U ≤ 1)
    (loss : 4 * Real.pi * k ^ 2 * e * U ≤ α)
    (hi : magnitude P.pinwheelCompletion δ d z ≤ k * e) :
    let tile := P.pinwheelCompletion
    let s := reading tile δ d z
    |field tile δ d (fun _ => 1) w m z - s| ≤ fitCost B * α * e ∧
    |weightedMean w D m (fun x => sectionAngle tile δ d (z.1 + x, z.2)) - s| ≤ α * e ∧
    anchorTilt tile δ d z.1 (z.1 + U) z.2 ≤ U * ((k + α) * e) := by
  intro tile s
  have dis := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨size, tilt, c, hc, err⟩ := fit.anchor hl hp hs
    (show z.1 ∈ Icc z.1 (z.1 + U) from ⟨le_rfl, le_add_of_nonneg_right pu.le⟩)
    (by linarith) hi
  rw [add_sub_cancel_left] at tilt
  refine ⟨?_, ?_, tilt⟩
  · let Z := phaseSection tile d z.2
    have t : Trace (fun x => Z (z.1 + x)) :=
      ⟨(measurable_phaseSection dis d z.2).comp (measurable_const.add measurable_id'),
        fun _ => (norm_phaseSection ..).le⟩
    have unit (x : ℝ) : ‖Z (z.1 + x)‖ = 1 := norm_phaseSection ..
    have unit' : ‖sectionPhase c s z.1‖ = 1 := (norm_sectionPhase ..).trans hc
    have eq : sectionTrace tile δ d (fun _ => 1) z.1 z.2 = fun x => Z (z.1 + x) := by
      funext x
      simp only [sectionTrace, Complex.ofReal_one, one_mul, Z]
    rw [ShortSlope.field, eq]
    exact slope_error pu hd len pb pe pa mass W t unit unit' size small loss
      ((shift_error Z c s z.1 pu.le).trans_le err)
  have cont : Continuous (fun x => sectionAngle tile δ d (z.1 + x, z.2)) :=
    (sectionAngle_smooth dis hp d).continuous.comp
      ((continuous_const.add continuous_id').prodMk continuous_const)
  apply W.toSectionWeight.error cont
  intro x hx
  have near : z.1 + x ∈ rowSpan (coords L d z).1 (3 * U) := by
    have first : (coords L d z).1 = z.1 := by cases d <;> rfl
    rw [first]
    constructor <;> linarith [hx.1, hx.2]
  have diff := ShortFit.component fit near
  rw [section_reading]
  unfold s
  cases d with
  | vertical => exact diff
  | horizontal =>
    change |signedField (Quarter.packing P).pinwheelCompletion δ (boardTurn L (z.2, z.1 + x)) -
      signedField (Quarter.packing P).pinwheelCompletion δ (boardTurn L z.swap)| ≤ _ at diff
    rw [Quarter.signed, Quarter.signed] at diff
    rw [reading, neg_sub_neg, abs_sub_comm]
    exact diff

end SquarePacking.Deficiency.WallEndpoints
