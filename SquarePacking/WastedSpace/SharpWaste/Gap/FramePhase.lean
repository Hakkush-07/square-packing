module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameAverage
public import SquarePacking.WastedSpace.SharpWaste.Gap.ColumnArea
public import SquarePacking.WastedSpace.SharpWaste.AxialPhase
import Mathlib.Tactic.Ring

/-! # A common high-frame phase from a family of clean rectangle tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι}
    {v c p l u : ℝ} {β : ℝ → ℂ}

theorem ColumnControl.interior (control : ColumnControl q H l u β)
    (dis : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0)
    {z : Point} (clean : CleanColumn q H l u z.1) (inside : z.2 ∈ Icc l u)
    {i} (hit : z ∈ (q i).openTile) :
    ‖axialPhase q z - β z.1‖ ≤ columnLoss q l u z.1 := by
  have eq : axialPhase q z = yPhase (q i) := by
    rw [axialPhase_interior dis hit,UnitSquare.verticalPhase,UnitSquare.verticalLift,
      UnitSquare.coord,high i (clean z.2 inside i hit),yPhase,foot]
    simp only [Real.sin_zero,Real.cos_zero,mul_zero,mul_one]
    congr 1
    ring
  rw [eq]
  exact control.2.2 z.1 clean z.2 inside i hit

/-- The first exceptional set contains individual bad points, the
second contains failed rectangles. No conditional probability law on
the remaining samples is used. The average is for the actual tile
phase, with the background phase in holes. -/
theorem frame_phase [Fintype ι]
    (dis : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (μ ρ : Measure ℝ) (ν : Measure Point)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (osc : 1 ≤ ∫ y, ‖mode p y.2 - mode p y.1‖ ∂ν)
    {G : Set Point} (mg : MeasurableSet G)
    (points : ∀ᵐ z ∂μ.prod ρ, z ∉ G →
      CleanColumn q H l u z.1 ∧ z.2 ∈ Icc l u ∧ ∃ i, z ∈ (q i).openTile)
    {F : Set (Point × Point)} (mf : MeasurableSet F)
    {E : Point × Point → ℝ} (ie : Integrable E ((μ.prod μ).prod ν)) (nn : ∀ z, 0 ≤ E z)
    (pairs : ∀ᵐ z ∂(μ.prod μ).prod ν, z ∉ F → RectangleTest q H v c p l u z.1 z.2 (E z)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∫ z, ‖axialPhase q z - w‖ ∂μ.prod ρ) ≤
      (∫ x, columnLoss q l u x ∂μ) + 2 * (μ.prod ρ).real G +
      ((∫ z, E z ∂(μ.prod μ).prod ν) + 4 * ((μ.prod μ).prod ν).real F) := by
  obtain ⟨β,control⟩ := column_control q H l u dis high
  obtain ⟨w,unit,mean⟩ := control.average low μ ν osc mf ie nn pairs
  have ig : Integrable (G.indicator fun _ => (2 : ℝ)) (μ.prod ρ) :=
    (integrable_const _).indicator mg
  have ib : Integrable (fun x => ‖β x - w‖) μ := by
    apply (integrable_const (2 : ℝ)).mono'
      (control.1.sub measurable_const).norm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by rw [control.2.1,unit]; norm_num)
  have ic := column_integrable q l u μ
  refine ⟨w,unit,?_⟩
  apply le_trans _ (add_le_add le_rfl mean)
  have paid : Integrable (fun z => columnLoss q l u z.1 +
      G.indicator (fun _ => (2 : ℝ)) z) (μ.prod ρ) := (ic.comp_fst ρ).add ig
  have eq : (∫ z, columnLoss q l u z.1 + G.indicator (fun _ => (2 : ℝ)) z +
      ‖β z.1 - w‖ ∂μ.prod ρ) = (∫ x, columnLoss q l u x ∂μ) +
      2 * (μ.prod ρ).real G + ∫ x, ‖β x - w‖ ∂μ := by
    rw [integral_add paid (ib.comp_fst ρ),integral_add (ic.comp_fst ρ) ig,
      integral_indicator mg,setIntegral_const,integral_fun_fst (columnLoss q l u),
      integral_fun_fst (fun x => ‖β x - w‖)]
    simp [smul_eq_mul,mul_comm]
  apply le_trans _ eq.le
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (paid.add (ib.comp_fst ρ))
  filter_upwards [points] with z hz
  apply (norm_sub_le_norm_sub_add_norm_sub _ (β z.1) _).trans
  apply add_le_add _ le_rfl
  dsimp only
  by_cases bad : z ∈ G
  · rw [indicator_of_mem bad]
    apply le_trans _ (le_add_of_nonneg_left (by unfold columnLoss; positivity))
    exact (norm_sub_le _ _).trans (by rw [norm_axialPhase,control.2.1]; norm_num)
  obtain ⟨clean,inside,_,hit⟩ := hz bad
  rw [indicator_of_notMem bad,add_zero]
  exact control.interior dis high clean inside hit

end SquarePacking.WastedSpace.SharpWaste.Gap
