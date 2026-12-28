module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds on the derivative after erasing the high tiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Topology

variable {ι : Type} {tile : ι → UnitSquare}

/-- A derivative bound using the size of the input alone. -/
theorem bounded_rate :
    ∃ K > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
    ∀ (g : UnitSquare → ℝ) (B : ℝ), 0 ≤ B → (∀ q, |g q| ≤ B) →
    ∀ p v, ‖v‖ ≤ 1 → |fderiv ℝ (smoothComponent tile g) p v| ≤ K * B := by
  let k := fun x => ‖fderiv ℝ angleKernel x‖
  have hc : Continuous (fderiv ℝ angleKernel) := contDiff_angleKernel.continuous_fderiv (by simp)
  have ik : Integrable k := (hc.integrable_of_hasCompactSupport (compact_angleKernel.fderiv ℝ)).norm
  have nk : 0 ≤ ∫ x, k x := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ x, k x) + 1,by positivity,?_⟩
  intro ι tile hd g B hb bound p v hv
  let f := tileField tile (g ∘ tile)
  have bd : ∀ i, |(g ∘ tile) i| ≤ B := fun _ => bound _
  have i : LocallyIntegrable f volume := locallyIntegrable_tileField tile hd _ hb bd
  have ig : Integrable (fun x => k (p - x) * B) := by
    rw [Measure.volume_eq_prod] at ik ⊢
    exact (ik.comp_sub_left p).mul_const _
  unfold smoothComponent
  rw [fderiv_convolution_apply _ i]
  have le : |∫ x, fderiv ℝ angleKernel (p - x) v * f x| ≤ ∫ x, k (p - x) * B := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ig
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_eq_abs (f x)]
    exact mul_le_mul ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv))
      (abs_tileField_le tile hd _ hb bd x) (abs_nonneg _) (norm_nonneg _)
  rw [integral_mul_const,Measure.volume_eq_prod,integral_sub_left_eq_self,
    ← Measure.volume_eq_prod] at le
  exact le.trans (by linarith)

/-- If only erased tiles are seen, convolution is locally zero. -/
theorem erased_zero (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (g : UnitSquare → ℝ) (p : Point) (none : ∀ i,
      (disk p 1 ∩ (tile i).closedTile).Nonempty → g (tile i) = 0) :
    fderiv ℝ (smoothComponent tile g) p = 0 := by
  let f := Complex.equivRealProdCLM.symm
  have near : ∀ᶠ y in 𝓝 p, dist (f y) (f p) < 1 / 2 :=
    (f.continuous.continuousAt (x := p)).tendsto.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
  have eq : smoothComponent tile g =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [near] with y hy
    change (∫ x, tileField tile (g ∘ tile) x * angleKernel (y - x)) = 0
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases h : angleKernel (y - x) = 0
    · exact mul_eq_zero_of_right _ h
    have dx : dist (f x) (f y) < 1 / 200 := angleKernel_support y h
    have inside : x ∈ disk p 1 := (dist_triangle (f x) (f y) (f p)).trans_lt (by linarith)
    apply mul_eq_zero_of_left
    by_cases hit : ∃ i, x ∈ (tile i).openTile
    · obtain ⟨i,hi⟩ := hit
      rw [tileField_of_mem tile hd _ hi]
      exact none i ⟨x,inside,(tile i).openTile_subset_closedTile hi⟩
    push Not at hit
    exact tileField_of_outside tile _ hit
  rw [eq.fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) p).fderiv

end SquarePacking.WastedSpace.SharpWaste.Gap
