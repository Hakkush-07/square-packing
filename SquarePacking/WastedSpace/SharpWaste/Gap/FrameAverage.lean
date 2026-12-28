module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameProduct
import Mathlib.Tactic.Linarith

/-! # Independent column samples with an explicit allowance for bad rectangles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

variable {ι : Type*} [Fintype ι] {q : ι → UnitSquare} {H : Finset ι}
    {v c p l u : ℝ} {β : ℝ → ℂ}

/-- The sample order is arbitrary. The price only involves the geometry
of the rectangle, holes in its columns and the horizontal phase. -/
def RectangleTest (q : ι → UnitSquare) (H : Finset ι) (v c p l u : ℝ)
    (x y : Point) (price : ℝ) :=
  let a := min x.1 x.2
  let b := max x.1 x.2
  let j := min y.1 y.2
  let k := max y.1 y.2
  CleanFrame q H a b j k ∧ CleanColumn q H l u a ∧ CleanColumn q H l u b ∧
    j ∈ Icc l u ∧ ∃ bl br tl tr, (a,j) ∈ (q bl).openTile ∧ (b,j) ∈ (q br).openTile ∧
      (a,k) ∈ (q tl).openTile ∧ (b,k) ∈ (q tr).openTile ∧
      frameCost q H v a b j k + 2 * (columnLoss q l u b + columnLoss q l u a +
        ‖horizontalPhase c p a j (q bl) - horizontalPhase c p a k (q tl)‖) ≤ price

private theorem order_norm (g : ℝ → ℂ) (x y : ℝ) :
    ‖g (max x y) - g (min x y)‖ = ‖g y - g x‖ := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
  rw [max_eq_left h,min_eq_right h,norm_sub_rev]

theorem RectangleTest.bound {x y : Point} {cost : ℝ}
    (test : RectangleTest q H v c p l u x y cost)
    (low : ∀ i ∉ H, |(q i).angle| ≤ v) (control : ColumnControl q H l u β) :
    ‖β x.2 - β x.1‖ * ‖mode p y.2 - mode p y.1‖ ≤ cost := by
  obtain ⟨f,left,right,inside,_,_,_,_,bl,br,tl,tr,price⟩ := test
  rw [← order_norm β x.1 x.2,← order_norm (mode p) y.1 y.2]
  exact (f.product low bl br tl tr control left right inside c p).trans price

private theorem unit_distance {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a - b‖ ≤ 2 :=
  (norm_sub_le a b).trans (by rw [ha,hb]; norm_num)

/-- Keep the original product distribution, even when the exceptional
set couples all four coordinates. The height pair may have any law
with mean oscillation at least one. -/
theorem ColumnControl.average (control : ColumnControl q H l u β)
    (low : ∀ i ∉ H, |(q i).angle| ≤ v) (μ : Measure ℝ) (ν : Measure Point)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (osc : 1 ≤ ∫ y, ‖mode p y.2 - mode p y.1‖ ∂ν)
    {F : Set (Point × Point)} (mf : MeasurableSet F)
    {E : Point × Point → ℝ} (ie : Integrable E ((μ.prod μ).prod ν)) (nn : ∀ z, 0 ≤ E z)
    (good : ∀ᵐ z ∂(μ.prod μ).prod ν, z ∉ F → RectangleTest q H v c p l u z.1 z.2 (E z)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∫ x, ‖β x - w‖ ∂μ) ≤
      (∫ z, E z ∂(μ.prod μ).prod ν) + 4 * ((μ.prod μ).prod ν).real F := by
  have unit := control.2.1
  have ig : Integrable (fun z : Point => ‖β z.2 - β z.1‖) (μ.prod μ) := by
    apply (integrable_const (2 : ℝ)).mono'
    · exact ((control.1.comp measurable_snd).sub
        (control.1.comp measurable_fst)).norm.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact unit_distance (unit _) (unit _)
  apply common_phase μ ν β unit ig _ osc
  let U := (μ.prod μ).prod ν
  have fi : Integrable (F.indicator fun _ => (4 : ℝ)) U := (integrable_const _).indicator mf
  have price : (∫ z, E z + F.indicator (fun _ => (4 : ℝ)) z ∂U) =
      (∫ z, E z ∂U) + 4 * U.real F := by
    rw [integral_add ie fi,integral_indicator mf,setIntegral_const,smul_eq_mul,mul_comm]
  apply le_trans _ price.le
  apply integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ie.add fi)
  filter_upwards [good] with z hz
  by_cases bad : z ∈ F
  · simp only [Pi.add_apply,indicator_of_mem bad]
    apply le_trans _ (le_add_of_nonneg_left (nn z))
    have dist := unit_distance (unit z.1.2) (unit z.1.1)
    have near := unit_distance (norm_mode p z.2.2) (norm_mode p z.2.1)
    exact (mul_le_mul dist near (norm_nonneg _) (by norm_num)).trans (by norm_num)
  simpa only [Pi.add_apply,indicator_of_notMem bad,add_zero] using (hz bad).bound low control

end SquarePacking.WastedSpace.SharpWaste.Gap
