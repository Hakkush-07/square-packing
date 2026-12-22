module

public import SquarePacking.WastedSpace.TailProfiles.Gradients
public import SquarePacking.Fourier.PhysicalMode
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An inclination window in the smoothed detector -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

theorem mollified :
    ∃ S ≥ (0 : ℝ), ∃ D > (0 : ℝ), ∀ {a : ℝ} {n : ℕ} (P : Packing (Fin n) a a)
      (ha : 0 ≤ a) {K R h : ℝ},
      let Q := P.realCompletion ha ha
      0 < P.waste → 0 < K → 0 < R → 0 < h →
      1 ≤ P.waste ^ 2 * h → 2 * (K * R) / P.waste ≤ 1 / 2 →
      let E := P.waste
      let L := E ^ 2
      let r := K * (R / E)
      let Λ := r ^ 2
      let U := 2 * (projection P r / E ^ 2) * variation P r
      ∀ {w : ℝ}, 0 < w → 2 * w ≤ 1 / 2 → ∀ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity Q.tiles w) (s d)),
      (∀ d : TransportDirection, d.ExteriorSection Q.tiles (s d)) →
      let Z := fun p => ((F .horizontal).scaledPackingPhase .horizontal Q.tiles r L p,
        (F .vertical).scaledPackingPhase .vertical Q.tiles r L p)
      ∀ (j l : ℤ) (M : ℝ), 1 ≤ |(j : ℝ)| → 1 ≤ |(l : ℝ)| →
        |(j : ℝ)| ≤ M → |(l : ℝ)| ≤ M → M * Λ ≤ 1 →
        let ψ (z : Point) :=
          Fourier.averagedInverseMode (Fourier.detectorMollifier h) Z j l (L⁻¹ • z)
        ContDiff ℝ 2 ψ ∧ (∀ p, ‖Fourier.directional (1, 0) ψ p‖ ≤ S) ∧
          (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧
          ENNReal.ofReal (1 / (|(j : ℝ)| * |(l : ℝ)|)) *
            (∫⁻ p, ‖Fourier.directional (0, 1) (Fourier.directional (1, 0) ψ) p‖ₑ) +
            (∫⁻ p, ENNReal.ofReal (Fourier.tileDerivativeError |(j : ℝ)| |(l : ℝ)|
              (tileField Q.tiles (fun i => slope r (Q.tiles i).inclination) ((1 : ℝ) ^ 2 • p))
              ψ p)) ≤
            ENNReal.ofReal (D * (L * (M * Λ + U) +
              (K * R + M * (K * R) ^ 2 + K * R / (E * h)) + (Λ + U) / h)) := by
  obtain ⟨C, hC, fields⟩ := exists_rescaledFieldBounds.{0}
  obtain ⟨S, hS, smooth⟩ := Fourier.exists_mollified_physical_bounds
  obtain ⟨D₀, hD₀, grad⟩ := weighted hC.le
  obtain ⟨D, hD, cost⟩ := Fourier.exists_smoothed_cost_of_grad.{0} hC.le hD₀
  refine ⟨S, hS, D, hD, ?_⟩
  intro a n P ha K R h Q hE hK hR₀ hh hwidth hsmall E L r Λ U w hw hwcap s F ext Z
    j l M hj hl hjM hlM hcut ψ
  let tile := Q.tiles
  have hL : 0 < L := sq_pos_of_pos hE
  have hr : 0 < r := mul_pos hK (div_pos hR₀ hE)
  have hr' : K * R / E = r := mul_div_assoc ..
  have hsmall' : 2 * r ≤ 1 / 2 := by simpa only [mul_div_assoc, hr'] using hsmall
  let f := rescaleField 1 L (transportSlope tile w)
  let H := rescaleField L L (transportSecant tile r)
  let γ := rescaleField E L (averagedInclination tile)
  let F' (d : TransportDirection) := macroPackingFlow d tile w hL (F d)
  have hd := Q.disjoint
  have hfields : RescaledFieldBounds C E (K * R) γ f H (w * E) := by
    have hfield := fields _ tile hd _ (isCompact_Icc.prod isCompact_Icc) Q.tilted
      E (K * R) hE (mul_pos hK hR₀) (hr' ▸ (hsmall'.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      Q.uncovered
    rw [hr'] at hfield
    have slope := fields _ tile hd _ (isCompact_Icc.prod isCompact_Icc) Q.tilted E (w * E) hE
      (mul_pos hw hE) (by rw [mul_div_cancel_right₀ _ hE.ne']; linarith) Q.uncovered
    rw [mul_div_cancel_right₀ _ hE.ne'] at slope
    exact hfield.with_velocity slope
  obtain ⟨k₁, k₂⟩ := hasCompactSupport_orientationFields tile hd
    (isCompact_Icc.prod isCompact_Icc) Q.tilted
  have kγ : HasCompactSupport γ := hasCompactSupport_rescaleField _ hL k₁
  have kf : HasCompactSupport f := hasCompactSupport_rescaleField _ hL
    (k₂.comp_left (smoothSaturation_zero w))
  have kH : HasCompactSupport H := hasCompactSupport_rescaleField _ hL
    (k₁.comp_left (g := fun x : ℝ => 2 * ((Real.cos (smoothSaturation r x))⁻¹ - 1)) (by simp))
  have cf : ContDiff ℝ ∞ f := contDiff_const.mul
    ((contDiff_transportSlope tile hd w).comp (contDiff_id.const_smul L))
  have cH : ContDiff ℝ ∞ H := contDiff_const.mul
    ((contDiff_transportSecant tile hd hr (by linarith [Real.pi_gt_three])).comp
      (contDiff_id.const_smul L))
  have mz (d : TransportDirection) := (F d).measurable_scaledPackingPhase d tile hd hr
    (by linarith [Real.pi_gt_three]) L
  have mZ : Measurable Z := (mz .horizontal).prodMk (mz .vertical)
  let κ := Fourier.detectorMollifier h
  obtain ⟨inst, support⟩ := Fourier.detectorMollifier_probability hh
  let : IsProbabilityMeasure κ := inst
  obtain ⟨c, cinc⟩ := P.exists_incoming_unit_phases Q hE r s F ext
  have hz (p : Point) (hp : p.1 ≤ c ∨ p.2 ≤ c) : Z (L⁻¹ • p) = (1, 1) :=
    Prod.ext (cinc .horizontal p hp) (cinc .vertical p hp)
  let u := Fourier.predictedMode F' H (j : ℝ) (l : ℝ)
  have hu : Fourier.averagedInverseMode κ Z j l =
      Fourier.spatialConvolution u (fun p => (Fourier.spatialMollifier h p : ℂ)) := by
    rw [Fourier.averagedInverseMode_mollifier h mZ]
    congr 1
    funext p
    change ((F .horizontal).scaledPackingPhase .horizontal tile r L p ^ j *
      (F .vertical).scaledPackingPhase .vertical tile r L p ^ l)⁻¹ = _
    rw [macroPackingFlow_phase, macroPackingFlow_phase]
    exact Fourier.predictedMode_inverse F' H j l p
  have cu := (Fourier.predictedMode_smooth F' cf cH (j : ℝ) (l : ℝ)).continuous
  obtain ⟨cs, _, bound⟩ := smooth hh hL hwidth cu (fun p => by
    simp [Fourier.predictedMode, Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  have speed : 2 * (w * E) / E ≤ 1 / 2 := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hE.ne']; exact hwcap
  have hvar : (∫ p, ‖physicalGradient H p‖) ≤ variation P r := by
    unfold H
    rw [integral_gradient_rescaleField hL.le hL
      ((contDiff_transportSecant tile hd hr (by linarith [Real.pi_gt_three])).differentiable
        (by simp)), div_self hL.ne', one_mul]
    exact le_rfl
  have up : 0 ≤ U := by
    have gp := projection_nonneg P r
    have vp := variation_nonneg P r
    unfold U
    positivity
  have analytic := cost tile hd hE (mul_pos hK hR₀).le (sq_nonneg r) hh speed
    hfields kγ cf kf cH kH _ F' (j : ℝ) (l : ℝ) M hj hl hjM hlM hcut
    (fun i => slope r (tile i).inclination) (fun _ => slope_cap ..) up
    (grad P ha r hE (mul_pos hK hR₀).le speed (by rw [hr']; linarith)
      hfields hvar cf kf cH kH _ F' _ _)
  have incoming : ∃ c' : ℝ, ∀ p : Point, p.1 ≤ c' ∨ p.2 ≤ c' → ψ p = 1 :=
    ⟨c - L * h, fun p hp => Fourier.averagedInverseMode_incoming hL κ support hz j l p hp⟩
  dsimp only [ψ] at incoming ⊢
  rw [hu] at incoming ⊢
  exact ⟨cs, bound, incoming, analytic⟩

end SquarePacking.WastedSpace.TailProfiles
