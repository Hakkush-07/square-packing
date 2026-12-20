module

public import SquarePacking.Fourier.SmoothedModeCost
public import SquarePacking.Fourier.IncomingMode
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Derivative bounds for one smoothed packing mode in physical coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking

private def macroPackingFlow {ι : Type*} (d : TransportDirection) (tile : ι → UnitSquare)
    (r : ℝ) {s L : ℝ} (hL : 0 < L) (F : TransverseFlow (d.velocity tile r) s) :
    TransverseFlow (d.sectionVelocity (rescaleField 1 L (transportSlope tile r))) (s / L) where
  position := (F.rescaled hL).position
  initial := (F.rescaled hL).initial
  bijective := (F.rescaled hL).bijective
  velocity t l := by
    have h (p : Point) : d.velocity tile r (L • p) =
        d.sectionVelocity (rescaleField 1 L (transportSlope tile r)) p := by
      cases d <;> simp [TransportDirection.sectionVelocity, rescaleField, Prod.smul_swap]
    rw [← h]
    exact (F.rescaled hL).velocity t l

private theorem macroPackingFlow_phase {ι : Type*} (d : TransportDirection) (tile : ι → UnitSquare)
    (r : ℝ) {w s L : ℝ} (hL : 0 < L) (F : TransverseFlow (d.velocity tile w) s) (p : Point) :
    F.scaledPackingPhase d tile r L p =
      gridPhase ((macroPackingFlow d tile w hL F).predictedLift
        (d.sectionRate (rescaleField L L (transportSecant tile r))) (d.physical.symm p)) := by
  have hg : d.sectionRate (rescaleField L L (transportSecant tile r)) =
      rescaleField L L (d.secantRate tile r) := by
    funext z
    simp only [TransportDirection.sectionRate, rescaleField, TransportDirection.secantRate,
      map_smul]
    ring
  rw [hg]
  change _ = gridPhase ((F.rescaled hL).predictedLift (rescaleField L L (d.secantRate tile r)) _)
  rw [F.predictedLift_rescaled hL]
  simp only [TransverseFlow.scaledPackingPhase, TransportDirection.scaledSection, map_smul]

/-- One spatial convolution smooths the inverse product of the two predicted
phases. The frequency and derivative bounds hold for any one mixed character. -/
theorem exists_mollified_packing_mode_bounds_at_scales :
    ∃ S ≥ (0 : ℝ), ∃ D > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b)
      {ι : Type} (Q : P.PlaneCompletion ι) {K R Λ h : ℝ},
      0 < P.waste → 0 < K → 0 < R → 0 ≤ Λ → 0 < h →
      1 ≤ P.waste ^ 2 * h → 2 * (K * R) / P.waste ≤ 1 / 2 →
      let E := P.waste
      let L := E ^ 2
      let r := K * (R / E)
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
              (truncatedInclination Q.tiles 1 Λ p) ψ p)) ≤
            ENNReal.ofReal (D * (L * (M * Λ + K * R / E) +
              (K * R + M * (K * R) ^ 2 + K * R / (E * h)) + (Λ + K * R / E) / h)) := by
  obtain ⟨C, hC, fields⟩ := exists_rescaledFieldBounds.{0}
  obtain ⟨S, hS, smooth⟩ := Fourier.exists_mollified_physical_bounds
  obtain ⟨D, hD, cost⟩ := Fourier.exists_smoothed_mode_cost.{0} hC.le
  refine ⟨S, hS, D, hD, ?_⟩
  intro a b n P ι Q K R Λ h hE hK hR₀ hΛ hh hwidth hsmall E L r w hw hwcap s F ext Z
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
  have analytic := cost tile hd hE (mul_pos hK hR₀).le hΛ hh speed
    (by rw [hr']; linarith) hfields kγ cf kf cH kH
    _ F' (j : ℝ) (l : ℝ) M hj hl hjM hlM hcut
  have incoming : ∃ c' : ℝ, ∀ p : Point, p.1 ≤ c' ∨ p.2 ≤ c' → ψ p = 1 :=
    ⟨c - L * h, fun p hp => Fourier.averagedInverseMode_incoming hL κ support hz j l p hp⟩
  dsimp only [ψ] at incoming ⊢
  rw [hu] at incoming ⊢
  exact ⟨cs, bound, incoming, analytic⟩

theorem exists_mollified_packing_mode_bounds :
    ∃ S ≥ (0 : ℝ), ∃ D > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b)
      {ι : Type} (Q : P.PlaneCompletion ι) {K R Λ h : ℝ},
      0 < P.waste → 0 < K → 0 < R → 0 ≤ Λ → 0 < h →
      1 ≤ P.waste ^ 2 * h → 2 * (K * R) / P.waste ≤ 1 / 2 →
      let E := P.waste
      let L := E ^ 2
      let r := K * (R / E)
      ∀ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity Q.tiles r) (s d)),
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
              (truncatedInclination Q.tiles 1 Λ p) ψ p)) ≤
            ENNReal.ofReal (D * (L * (M * Λ + K * R / E) +
              (K * R + M * (K * R) ^ 2 + K * R / (E * h)) + (Λ + K * R / E) / h)) := by
  obtain ⟨S,hS,D,hD,modes⟩ := exists_mollified_packing_mode_bounds_at_scales
  refine ⟨S,hS,D,hD,?_⟩
  intro a b n P ι Q K R Λ h he hk hr hl hh width cap E L r
  exact modes P Q he hk hr hl hh width cap (mul_pos hk (div_pos hr he))
    (by simpa only [mul_div_assoc] using cap)

end SquarePacking
