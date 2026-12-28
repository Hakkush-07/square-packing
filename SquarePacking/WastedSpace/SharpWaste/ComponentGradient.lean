module

public import SquarePacking.WastedSpace.SharpWaste.FieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiating the fixed small kernel

The cancellation argument for the orientation kernel also works at
radius 1/200. The same estimate will apply to both capped components
and to the tapered tangent.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Filter

private theorem continuous_kernelDerivative : Continuous (fderiv ℝ angleKernel) :=
  contDiff_angleKernel.continuous_fderiv (by simp)

theorem fderiv_convolution_apply (u : Point → ℝ) (hu : LocallyIntegrable u volume)
    (p v : Point) :
    fderiv ℝ (convolution u angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume) p v =
      ∫ x, fderiv ℝ angleKernel (p - x) v * u x := by
  let : (volume : Measure Point).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd := HasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    compact_angleKernel hu (contDiff_angleKernel.of_le (by simp)) p
  rw [hd.fderiv, convolution_precompR_apply _ hu (compact_angleKernel.fderiv ℝ)
    continuous_kernelDerivative p v]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_comm _ _

/-- Each directional derivative of the translated unit-mass kernel has zero integral. -/
private theorem integral_angleKernel_fderiv_sub (p v : Point) :
    ∫ x, fderiv ℝ angleKernel (p - x) v = 0 := by
  have hconst : convolution (fun _ : Point => (1 : ℝ)) angleKernel
      (ContinuousLinearMap.mul ℝ ℝ) volume = fun _ => 1 := by
    funext y
    change (∫ x, 1 * angleKernel (y - x)) = 1
    simpa only [one_mul] using integral_angleKernel_sub y
  have h := fderiv_convolution_apply (fun _ => 1) (locallyIntegrable_const 1) p v
  rw [hconst] at h
  simpa using h.symm

private theorem support_directional_kernel (p v : Point) :
    Function.support (fun x => fderiv ℝ angleKernel (p - x) v) ⊆ disk p 3 := by
  intro x hx
  apply (angleKernel_support p).trans (disk_mono _ (by norm_num))
  intro hz
  change angleKernel (p - x) = 0 at hz
  have hmin : IsLocalMin angleKernel (p - x) :=
    Eventually.of_forall fun y => hz.le.trans (angleKernel_nonneg y)
  exact hx (congrArg (fun L : Point →L[ℝ] ℝ => L v) hmin.fderiv_eq_zero)

private theorem integrable_shifted_kernelDerivative (p : Point) :
    Integrable (fun x => ‖fderiv ℝ angleKernel (p - x)‖) := by
  rw [Measure.volume_eq_prod]
  exact ((continuous_kernelDerivative.integrable_of_hasCompactSupport
    (compact_angleKernel.fderiv ℝ)
    (μ := (volume : Measure ℝ).prod volume)).norm.comp_sub_left p)

/-- A local oscillation bound for a tile weight controls the derivative of its average.
The second term accounts for uncovered points in the averaging disk. -/
private theorem norm_fderiv_component_le {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i k => Disjoint (tile i).openTile (tile k).openTile)
    (g : UnitSquare → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |g (tile i)| ≤ B) (p : Point)
    {e : ℝ} (he : 0 ≤ e)
    (hosc : ∀ i k, (disk p 4 ∩ (tile i).closedTile).Nonempty →
      (disk p 4 ∩ (tile k).closedTile).Nonempty → |g (tile i) - g (tile k)| ≤ e)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x, ‖fderiv ℝ angleKernel x‖ ≤ M) :
    ‖fderiv ℝ (smoothComponent tile g) p‖ ≤
      (∫ x, ‖fderiv ℝ angleKernel x‖) * e +
      M * B * (localWaste (⋃ i, (tile i).closedTile)ᶜ 10 p).toReal := by
  obtain ⟨r, hr, hnear⟩ : ∃ r : ℝ, |r| ≤ B ∧
      ∀ i, (disk p 4 ∩ (tile i).closedTile).Nonempty → |g (tile i) - r| ≤ e := by
    by_cases h : ∃ k, (disk p 4 ∩ (tile k).closedTile).Nonempty
    · obtain ⟨k, hk⟩ := h
      exact ⟨g (tile k), hb k, fun i hi => hosc i k hi hk⟩
    · exact ⟨0, by simpa using hB, fun i hi => (h ⟨i, hi⟩).elim⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let κ (x : Point) := fderiv ℝ angleKernel (p - x) v
  let raw := tileField tile (g ∘ tile)
  have hmajor (x : Point) : |κ x| ≤ ‖fderiv ℝ angleKernel (p - x)‖ := by
    simpa only [κ, hv, mul_one, Real.norm_eq_abs] using
      (fderiv ℝ angleKernel (p - x)).le_opNorm v
  have hκcont : Continuous κ :=
    (continuous_kernelDerivative.comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hshift := integrable_shifted_kernelDerivative p
  have hκ : Integrable κ := hshift.mono' hκcont.aestronglyMeasurable (Eventually.of_forall hmajor)
  have hL₁ : (∫ x, |κ x|) ≤ ∫ x, ‖fderiv ℝ angleKernel x‖ := by
    refine (integral_mono hκ.abs hshift hmajor).trans_eq ?_
    rw [Measure.volume_eq_prod]
    exact integral_sub_left_eq_self (fun x => ‖fderiv ℝ angleKernel x‖) _ p
  have hraw := hκ.mul_bdd (measurable_tileField tile hd (g ∘ tile)).aestronglyMeasurable
    (Eventually.of_forall (abs_tileField_le tile hd (g ∘ tile) hB hb))
  have hc : (∫ x, κ x * (raw x - r)) = ∫ x, κ x * raw x := by
    simp_rw [mul_sub]
    rw [integral_sub hraw (hκ.mul_const r), integral_mul_const,
      show (∫ x, κ x) = 0 from integral_angleKernel_fderiv_sub p v, zero_mul, sub_zero]
  have hdir := fderiv_convolution_apply raw
    (locallyIntegrable_tileField tile hd (g ∘ tile) hB hb) p v
  change fderiv ℝ (smoothComponent tile g) p v = ∫ x, κ x * raw x at hdir
  rw [Real.norm_eq_abs, hdir, ← hc]
  refine (tileField_test_error_le tile hd (g ∘ tile) hB hb p hκ (support_directional_kernel p v)
    hM (fun x => (hmajor x).trans (hm _)) he hnear).trans ?_
  gcongr

theorem component_gradient {K : ℝ} (hk : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ g : UnitSquare → ℝ, (∀ q, |g q| ≤ K) →
      (∀ q r, |g q - g r| ≤ K * orientationDist q.angle r.angle) →
      ∀ p, ‖fderiv ℝ (smoothComponent tile g) p‖ ≤ C * wasteAt tile p := by
  obtain ⟨A, ha, geom⟩ := exists_orientationDist_le_localWaste.{0}
  obtain ⟨M, hm⟩ := (compact_angleKernel.fderiv ℝ).exists_bound_of_continuous
    continuous_kernelDerivative
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  let B := ∫ x, ‖fderiv ℝ angleKernel x‖
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 + B * (K * A) + M * K, by positivity, ?_⟩
  intro ι tile hd g hbound lip p
  have w := wasteAt_nonneg tile p
  have step := norm_fderiv_component_le tile hd g hk.le (fun i => hbound _) p
    (show 0 ≤ K * (A * wasteAt tile p) by positivity)
    (fun i j hi hj => (lip _ _).trans
      (mul_le_mul_of_nonneg_left (geom ι tile hd p i j hi hj) hk.le)) hM hm
  apply step.trans
  change B * (K * (A * wasteAt tile p)) + M * K * wasteAt tile p ≤ _
  linarith only [w]

end SquarePacking.WastedSpace.SharpWaste
