module

public import SquarePacking.CubePacking.Asymptotics.Consequences
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The angular first moment from smoothed face-normal conservation

Integration by parts against a coordinate gives the first moment of the flux.
For a fixed, normalized compact smoothing kernel the remaining geometric input
is an L¹ bound on the divergence of the smoothed angular field. -/

public section
noncomputable section

open MeasureTheory Set Function
open scoped Convolution Pointwise

namespace SquarePacking.HypercubePacking

/-- Divergence in the three physical coordinate directions. -/
def cubicDivergence (G : Fin 3 → Point 3 → ℝ) (x : Point 3) : ℝ :=
  ∑ j, fderiv ℝ (G j) x (Pi.single j 1)

private theorem integral_coordinate_divergence (G : Fin 3 → Point 3 → ℝ)
    (smooth : ∀ j, ContDiff ℝ 1 (G j)) (compact : ∀ j, HasCompactSupport (G j)) :
    (∫ x, G 0 x) = -(∫ x : Point 3, x 0 * cubicDivergence G x) := by
  let e (j : Fin 3) : Point 3 := Pi.single j 1
  let z : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hz (x : Point 3) : fderiv ℝ z x = z := z.hasFDerivAt.fderiv
  have hD (j) : Continuous (fun x => fderiv ℝ (G j) x (e j)) :=
    ((smooth j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (j) : Integrable (fun x => z x * fderiv ℝ (G j) x (e j)) :=
    (z.continuous.mul (hD j)).integrable_of_hasCompactSupport
      ((compact j).fderiv_apply ℝ (e j)).mul_left
  have hpart (j : Fin 3) :
      (∫ x, z x * fderiv ℝ (G j) x (e j)) = -∫ x, z (e j) * G j x := by
    have h₂ : Integrable (fun x => z (e j) * G j x) :=
      ((smooth j).continuous.integrable_of_hasCompactSupport (compact j)).const_mul _
    have h₃ : Integrable (fun x => z x * G j x) :=
      (z.continuous.mul (smooth j).continuous).integrable_of_hasCompactSupport (compact j).mul_left
    simpa only [hz] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := e j) (f := z) (g := G j) (by simpa only [hz] using h₂) (hi j) h₃
      (fun _ _ => z.differentiableAt)
      (fun _ _ => ((smooth j).differentiable one_ne_zero).differentiableAt)
  simp only [cubicDivergence, Finset.mul_sum]
  change _ = -∫ x, ∑ j, z x * fderiv ℝ (G j) x (e j)
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [hpart, integral_const_mul, Finset.sum_neg_distrib, neg_neg]
  simp [z, e, Pi.single_apply]

namespace Packing

/-- The unsmoothed angular field, zero on gaps. The axis-aligned exterior grid
also has zero angular flux in this direction. -/
@[expose] def angularComponent {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (j : Fin 3)
    (x : Point 3) : ℝ :=
  ∑ i, (P.tile i).openTile.indicator (fun _ => (P.tile i).faceFlux (UnitCube.angularWeight 0) j) x

private theorem angular_integrable {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (j : Fin 3) :
    Integrable (P.angularComponent j) := by
  apply integrable_finsetSum
  intro i _
  apply (integrable_indicator_iff (P.tile i).isOpen_openTile.measurableSet).mpr
  exact integrableOn_const (by simp)

private theorem support_angular {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (j : Fin 3) :
    support (P.angularComponent j) ⊆ container 3 s := by
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem
    (fun hmem => h (P.contained i ((P.tile i).openTile_subset_closedTile hmem))) _

/-- Convolution of the tile field with a fixed scalar kernel. -/
def smoothedAngular {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (φ : Point 3 → ℝ) (j : Fin 3) :
    Point 3 → ℝ := P.angularComponent j ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ

/-- The transverse angular flux is unchanged in total by a normalized smoothing kernel. -/
theorem integral_smoothedAngular {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) {φ : Point 3 → ℝ}
    (hφ : Integrable φ) (mass : ∫ x, φ x = 1) (j : Fin 3) :
    (∫ x, P.smoothedAngular φ j x) = ∑ i, (P.tile i).faceFlux (UnitCube.angularWeight 0) j := by
  rw [smoothedAngular, integral_convolution _ (P.angular_integrable j) hφ, mass]
  simp only [ContinuousLinearMap.mul_apply', mul_one, angularComponent]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_indicator_iff (P.tile i).isOpen_openTile.measurableSet).mpr
      (integrableOn_const (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (P.tile i).isOpen_openTile.measurableSet]
  simp [measureReal_def]

/-- Testing the tile flux against a translated derivative of the kernel computes
the divergence of its smoothing pointwise. -/
theorem divergence_smoothedAngular_eq {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ) (x : Point 3) :
    cubicDivergence (P.smoothedAngular φ) x =
      ∑ j, ∫ y, P.angularComponent j y * fderiv ℝ φ (x - y) (Pi.single j 1) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [smoothedAngular, (compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (P.angular_integrable j).locallyIntegrable smooth x).fderiv]
  exact convolution_precompR_apply _ (P.angular_integrable j).locallyIntegrable (compact.fderiv ℝ)
    (smooth.continuous_fderiv one_ne_zero) x (Pi.single j 1)

/-- Integration by parts converts the L¹ divergence of the actual smoothed field to
a bound on the sum of the tile fluxes. R bounds the kernel's support in direction 0. -/
theorem angularMoment_le_divergence {n : ℕ} {s R : ℝ} (P : Packing 3 (Fin n) s)
    {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) (mass : ∫ x, φ x = 1)
    (radius : ∀ x ∈ support φ, |x 0| ≤ R) :
    ∑ i, (P.tile i).faceFlux (UnitCube.angularWeight 0) 0 ≤
      (s + R) * ∫ x, |cubicDivergence (P.smoothedAngular φ) x| := by
  let G := P.smoothedAngular φ
  have hC (j) : ContDiff ℝ 1 (G j) :=
    compact.contDiff_convolution_right _ (P.angular_integrable j).locallyIntegrable smooth
  have hP (j) : HasCompactSupport (P.angularComponent j) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (P.support_angular j) (isClosed_Icc : IsClosed (container 3 s)))
  have hK (j) : HasCompactSupport (G j) :=
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (hP j) compact
  have hsupp (j) : tsupport (G j) ⊆ {x : Point 3 | |x 0| ≤ s + R} := by
    apply closure_minimal _ (isClosed_le (continuous_apply 0).abs continuous_const)
    intro x hx
    obtain ⟨y, hy, u, hu, rfl⟩ := support_convolution_subset
      (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hx
    have hy' := P.support_angular j hy
    exact (abs_add_le (y 0) (u 0)).trans (add_le_add
      (by rw [abs_of_nonneg (hy'.1 0)]; exact hy'.2 0) (radius u hu))
  have hD (j) : Continuous (fun x => fderiv ℝ (G j) x (Pi.single j 1)) :=
    ((hC j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv : Continuous (cubicDivergence G) := continuous_finsetSum _ fun j _ => hD j
  have hcomp : HasCompactSupport (cubicDivergence G) := by
    let d (j : Fin 3) (x : Point 3) := fderiv ℝ (G j) x (Pi.single j 1)
    have he : cubicDivergence G = d 0 + d 1 + d 2 :=
      funext fun x => Fin.sum_univ_three (fun j => d j x)
    rw [he]
    exact (((hK 0).fderiv_apply ℝ _).add ((hK 1).fderiv_apply ℝ _)).add ((hK 2).fderiv_apply ℝ _)
  have hpoint (x : Point 3) : |x 0 * cubicDivergence G x| ≤ (s + R) * |cubicDivergence G x| := by
    by_cases h : |x 0| ≤ s + R
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · have he : cubicDivergence G x = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_contra hn
        exact h (hsupp j ((tsupport_fderiv_apply_subset ℝ _) (subset_closure hn)))
      simp [he]
  have hi : Integrable (fun x : Point 3 => x 0 * cubicDivergence G x) :=
    ((continuous_apply 0).mul hdiv).integrable_of_hasCompactSupport hcomp.mul_left
  have hi' : Integrable (cubicDivergence G) := hdiv.integrable_of_hasCompactSupport hcomp
  have hφ : Integrable φ := smooth.continuous.integrable_of_hasCompactSupport compact
  rw [← P.integral_smoothedAngular hφ mass 0]
  change (∫ x, G 0 x) ≤ _
  rw [integral_coordinate_divergence G hC hK]
  calc
    _ ≤ ∫ x : Point 3, |x 0 * cubicDivergence G x| :=
      (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x : Point 3 => x 0 * cubicDivergence G x))
    _ ≤ ∫ x, (s + R) * |cubicDivergence G x| := integral_mono hi.abs (hi'.abs.const_mul _) hpoint
    _ = _ := integral_const_mul ..

end Packing

/-- Smoothed conservation for the single angular weight needed for the linear bound. -/
@[expose] def CubicSmoothedConservation (φ : Point 3 → ℝ) (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop, ∀ (n : ℕ) (s : ℝ) (P : Packing 3 (Fin n) s),
    0 ≤ s → s < k →
      (∫ x, |cubicDivergence (P.smoothedAngular φ) x|) ≤ A * ((k : ℝ) ^ 3 - n)

/-- The fixed-weight smoothed divergence estimate from local conservation suffices
for the cubic first moment. All operations use the packing's actual tile field. -/
theorem angularMoment_of_smoothed_divergence {A R : ℝ} (hR : 0 ≤ R)
    {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ)
    (mass : ∫ x, φ x = 1) (radius : ∀ x ∈ support φ, |x 0| ≤ R)
    (bound : CubicSmoothedConservation φ A) :
    CubicAngularMoment ((1 + R) * A) := by
  unfold CubicAngularMoment
  filter_upwards [bound, Filter.eventually_ge_atTop 1] with k hb hk
  intro n s P hs hsk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 ≤ (k : ℝ) ^ 3 - n := by
    have h := (P.card_le_volume hs).trans (pow_le_pow_left₀ hs hsk.le 3)
    simpa using h
  have hlen : s + R ≤ (1 + R) * k := by nlinarith [mul_le_mul_of_nonneg_right hk' hR]
  have h := P.angularMoment_le_divergence smooth compact mass radius
  refine h.trans ((mul_le_mul hlen (hb n s P hs hsk) (integral_nonneg fun _ => abs_nonneg _)
    (by positivity)).trans_eq ?_)
  ring

end SquarePacking.HypercubePacking
