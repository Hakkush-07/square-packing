module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normal derivatives of the physical velocities
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Topology

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

private theorem weighted (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (p : Point) (g : UnitSquare → ℝ) {B : ℝ} (hb : 0 ≤ B) (h : ∀ v, |g v| ≤ B) :
    Integrable (fun x => tileField tile (g ∘ tile) x * angleKernel (p - x)) := by
  have w := (integrable_angleKernel_sub p).mul_bdd (measurable_tileField tile hd
    (g ∘ tile)).aestronglyMeasurable
    (Eventually.of_forall (abs_tileField_le tile hd (g ∘ tile) hb (fun i => h _)))
  exact w.congr (Eventually.of_forall fun _ => mul_comm _ _)

/-- A local identity suffices. This applies to the full slope on all
sites and to the slope with high tiles erased on sites far from them. -/
theorem velocity_germ
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (g : UnitSquare → ℝ) (p : Point)
    (agree : ∀ i, (disk p 1 ∩ (tile i).openTile).Nonempty →
      g (tile i) = Real.tan (signedCap δ (tile i))) :
    smoothComponent tile g =ᶠ[𝓝 p]
      signedField tile δ + δ ^ 2 • smoothComponent tile (correction δ) := by
  let f := Complex.equivRealProdCLM.symm
  have near : ∀ᶠ y in 𝓝 p, dist (f y) (f p) < 1 / 2 :=
    (f.continuous.continuousAt (x := p)).tendsto.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [near] with y hy
  let T := fun h x => tileField tile (h ∘ tile) x * angleKernel (y - x)
  change (∫ x, T g x) = (∫ x, T (signedCap δ) x) + δ ^ 2 * ∫ x, T (correction δ) x
  rw [← integral_const_mul,← integral_add
    (weighted hd y _ hp.le (abs_signedCap_le hp.le))
    ((weighted hd y _ (by norm_num : (0 : ℝ) ≤ 36) (correction_bounds hp hs).1).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold T
  by_cases kernel : angleKernel (y - x) = 0
  · simp [kernel]
  have dx : dist (f x) (f y) < 1 / 200 := by
    exact angleKernel_support y kernel
  have inside : x ∈ disk p 1 := (dist_triangle (f x) (f y) (f p)).trans_lt (by linarith)
  by_cases h : ∃ i, x ∈ (tile i).openTile
  · obtain ⟨i,hi⟩ := h
    simp only [tileField_of_mem tile hd _ hi,Function.comp_apply,agree i ⟨x,inside,hi⟩,correction]
    field_simp
    ring
  push Not at h
  simp [tileField_of_outside tile _ h]

theorem velocity_rate :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ (g : UnitSquare → ℝ) (p v : Point),
      ‖v‖ ≤ 1 → (∀ i, (disk p 1 ∩ (tile i).openTile).Nonempty →
        g (tile i) = Real.tan (signedCap δ (tile i))) →
      |fderiv ℝ (smoothComponent tile g) p v| ≤ |fderiv ℝ (signedField tile δ) p v| +
        δ ^ 2 * C * wasteAt tile p := by
  obtain ⟨C,pc,grad⟩ := component_gradient (by norm_num : (0 : ℝ) < 36)
  refine ⟨C,pc,?_⟩
  intro ι tile hd δ hp hs g p v hv agree
  obtain ⟨bd,lip⟩ := correction_bounds hp hs
  have diff := ((smoothComponent_regular hd (by norm_num : (0 : ℝ) ≤ 36) bd).1.differentiable
    (by simp) p).hasFDerivAt
  have der := ((contDiff_signedField tile hd hp).differentiable (by simp) p).hasFDerivAt
  rw [(velocity_germ hd hp hs g p agree).fderiv_eq,
    (der.add (diff.const_smul (δ ^ 2))).fderiv,add_apply,smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg δ),mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
  rw [← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (grad tile hd _ bd lip p)

end SquarePacking.WastedSpace.SharpWaste.Gap
