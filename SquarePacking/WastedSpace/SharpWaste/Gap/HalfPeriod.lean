module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FramePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A deterministic height separation in the rectangle test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

/-- For a negative tilt this samples downwards. The rectangle itself
uses the two heights in increasing order. -/
def halfPair (p t : ℝ) : Point := (t, t + 1 / (2 * p))

theorem half_oscillation {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    ‖mode p (halfPair p t).2 - mode p (halfPair p t).1‖ = 2 := by
  have h : gridPhase (1 / 2) = -1 := by simpa [halfSide] using gridPhase_halfSide 0
  have eq : mode p (t + 1 / (2 * p)) = -mode p t := by
    rw [mode,show p * (t + 1 / (2 * p)) = p * t + 1 / 2 by field_simp,
      gridPhase_add,h,mul_neg_one]
    rfl
  change ‖mode p (t + 1 / (2 * p)) - mode p t‖ = 2
  rw [eq,← neg_add',norm_neg,← two_mul,norm_mul,norm_mode,mul_one]
  norm_num

def heightPairs (p : ℝ) (ρ : Measure ℝ) := ρ.map (halfPair p)

theorem half_mean {p : ℝ} (hp : p ≠ 0) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (∫ y, ‖mode p y.2 - mode p y.1‖ ∂heightPairs p ρ) = 2 := by
  have mh : Measurable (halfPair p) := measurable_id'.prodMk (measurable_id'.add measurable_const)
  have m : Continuous (fun y : Point => ‖mode p y.2 - mode p y.1‖) :=
    ((continuous_mode p).comp continuous_snd |>.sub ((continuous_mode p).comp continuous_fst)).norm
  rw [heightPairs,integral_map mh.aemeasurable m.aestronglyMeasurable]
  simp [half_oscillation hp]

/-- One random height suffices. It is independent of the columns but
the second height is fixed by the first. There is no oscillation
hypothesis and no need to partition the height interval into strips. -/
theorem half_period_phase {ι : Type*} [Fintype ι] {q : ι → UnitSquare} {H : Finset ι}
    {v c p l u : ℝ} (hp : p ≠ 0)
    (dis : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (μ ρ τ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    {G : Set Point} (mg : MeasurableSet G)
    (points : ∀ᵐ z ∂μ.prod ρ, z ∉ G →
      CleanColumn q H l u z.1 ∧ z.2 ∈ Icc l u ∧ ∃ i, z ∈ (q i).openTile)
    {F : Set (Point × Point)} (mf : MeasurableSet F)
    {E : Point × Point → ℝ} (ie : Integrable E ((μ.prod μ).prod (heightPairs p τ)))
    (nn : ∀ z, 0 ≤ E z)
    (pairs : ∀ᵐ z ∂(μ.prod μ).prod (heightPairs p τ), z ∉ F →
      RectangleTest q H v c p l u z.1 z.2 (E z)) :
    let ν := heightPairs p τ
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∫ z, ‖axialPhase q z - w‖ ∂μ.prod ρ) ≤
      (∫ x, columnLoss q l u x ∂μ) + 2 * (μ.prod ρ).real G +
      ((∫ z, E z ∂(μ.prod μ).prod ν) + 4 * ((μ.prod μ).prod ν).real F) := by
  have mh : Measurable (halfPair p) := measurable_id'.prodMk (measurable_id'.add measurable_const)
  let : IsProbabilityMeasure (heightPairs p τ) :=
    (Measure.isProbabilityMeasure_map_iff mh.aemeasurable).2 inferInstance
  exact frame_phase dis high low μ ρ (heightPairs p τ)
    ((by norm_num : (1 : ℝ) ≤ 2).trans_eq (half_mean hp τ).symm) mg points mf ie nn pairs

end SquarePacking.WastedSpace.SharpWaste.Gap
