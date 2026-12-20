module

public import SquarePacking.Transport.RealPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase prediction with a uniform bound on the angles

The velocity and secant fields agree at every cutoff above four times
the largest inclination. Stop trajectories at a small fixed cost but
differentiate the very same predictions at the much smaller tilt scale.
The fixed stopping cost loses only a small fraction of the actual energy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BoundedTilt

variable {n : ℕ} {L t : ℝ}

private theorem inclination_cap (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (ht : 0 < t) (cap : ∀ i, (P.tile i).inclination ≤ t) (p : Point) :
    |averagedInclination P.pinwheelCompletion p| ≤ t := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have h (i) : |(tile i).inclination| ≤ t := by
    rw [abs_of_nonneg (tile i).inclination_nonneg]
    cases i with
    | inl j => exact cap j
    | inr z =>
      have h0 : (tile (Sum.inr z)).inclination = 0 := gridSquare_inclination (z.1.gridIndex z.2)
      exact h0.le.trans ht.le
  let w (i) := (tile i).inclination
  rw [averagedInclination,averagedTileField_eq]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono (integrable_kernel_mul_tileField tile hd w ht.le h p).abs
    ((integrable_orientationKernel_sub p).mul_const t) ?_).trans_eq ?_
  · intro x
    dsimp only
    rw [abs_mul,abs_of_nonneg (orientationKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_tileField_le tile hd w ht.le h x)
      (orientationKernel_nonneg _)
  · rw [integral_mul_const,integral_orientationKernel_sub,one_mul]

theorem same_fields (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (ht : 0 < t) (cap : ∀ i, (P.tile i).inclination ≤ t) {r : ℝ} (hr : 4 * t ≤ r) :
    transportSlope P.pinwheelCompletion r = transportSlope P.pinwheelCompletion (4 * t) ∧
    transportSecant P.pinwheelCompletion r = transportSecant P.pinwheelCompletion (4 * t) := by
  have pos : 0 < 4 * t := by positivity
  have h := inclination_cap P hl ht cap
  constructor
  · funext p
    have z := (abs_averagedSlope_le P.pinwheelCompletion
      (P.pinwheelCompletion_disjoint hl hl) p).trans (mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self _) (h p)) (by norm_num : (0 : ℝ) ≤ 4))
    exact (smoothSaturation_eq_self (pos.trans_le hr) (z.trans hr)).trans
      (smoothSaturation_eq_self pos z).symm
  · funext p
    have z := (h p).trans (show t ≤ 4 * t by linarith)
    rw [transportSecant,transportSecant,smoothSaturation_eq_self (pos.trans_le hr) (z.trans hr),
      smoothSaturation_eq_self pos z]

/-- Uniform error bounds for the two predicted phases. The fraction
of energy on the right can be absorbed after adding the two errors. -/
theorem exists_prediction :
    ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < P.waste → ∀ {t : ℝ}, 0 < t → t ≤ δ →
      (∀ i, (P.tile i).inclination ≤ t) →
      let E := P.waste
      let tile := P.pinwheelCompletion
      let T := 2 * E * t
      ∃ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (4*t)) (s d))
        (G : Set Point),
        (∀ d : TransportDirection, d.ExteriorSection tile (s d)) ∧ MeasurableSet G ∧
        (∫⁻ p in Gᶜ, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal (A*t) ∧
        ∀ d : TransportDirection,
          (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity T p) *
            ‖d.phase tile (d.scaledSection (E ^ 2) p) -
              (F d).scaledPackingPhase d tile (4*t) (E ^ 2) p‖ₑ) ≤
                ENNReal.ofReal (P.angularEnergy / E ^ 2 / 16 + A*t) := by
  obtain ⟨C,K,η,hC,hK,hη,pred⟩ := exists_pinwheel_directional_prediction_of_energy.{0}
  let u := min η (min 1 (1 / (32 * C)))
  have hu : 0 < u := lt_min hη (lt_min one_pos (by positivity))
  have u1 : u ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have ub := (le_div_iff₀ (by positivity : 0 < 32 * C)).mp
    (show u ≤ 1 / (32 * C) from (min_le_right ..).trans (min_le_right ..))
  refine ⟨4*C/u,by positivity,K*u/4,by positivity,?_⟩
  intro L n P hl he t ht hδ cap E tile T
  let R := E * u
  let q := P.angularEnergy / E ^ 2
  have ep : 0 < E := he
  have hr : 0 < R := mul_pos ep hu
  have tq : 0 < T := by unfold T; positivity
  have qe : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have qp : 0 ≤ q := by unfold q; positivity
  have ratio : R / E = u := mul_div_cancel_left₀ _ ep.ne'
  have cutoff : R / P.waste ≤ η := ratio.le.trans (min_le_left ..)
  have h := P.simultaneous_with_error (by positivity) hC he tq.le hr
    (pred _ P hl hl T R he tq.le hr cutoff q qp (by
      change _ ≤ P.angularEnergy / E ^ 2 * E ^ 2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 ep.ne')]))
  obtain ⟨v,w⟩ := same_fields P hl ht cap (show 4*t ≤ K * (R / E) by rw [ratio]; linarith)
  unfold Packing.SimultaneousPhasePrediction at h
  dsimp only [TransportDirection.velocity,TransverseFlow.scaledPackingPhase,
    TransportDirection.secantRate] at h
  rw [v] at h
  have rate (d : TransportDirection) : d.secantRate P.pinwheelCompletion (K * (R / P.waste)) =
      d.secantRate P.pinwheelCompletion (4*t) := by
    funext p
    unfold TransportDirection.secantRate
    unfold E at w
    rw [w]
  simp_rw [rate] at h
  obtain ⟨s,F,G,ext,mG,bad,good⟩ := h
  refine ⟨s,F,G,ext,mG,bad.trans (ENNReal.ofReal_le_ofReal ?_),fun d =>
    (good d).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact le_of_eq (by unfold R T; field_simp; ring)
  · change 2*C*(q*(R^2/E^2)+T/E) ≤ q/16 + 4*C/u*t
    rw [← div_pow,ratio,show T / E = 2*t by unfold T; field_simp]
    have qcost : 2*C*u^2 ≤ 1/16 := by
      linarith only [mul_le_mul_of_nonneg_right ub hu.le,u1]
    have tc : 4*C ≤ 4*C/u := (le_div_iff₀ hu).mpr
      (mul_le_of_le_one_right (by positivity) u1)
    linarith only [mul_le_mul_of_nonneg_right qcost qp,mul_le_mul_of_nonneg_right tc ht.le]

end SquarePacking.WastedSpace.BoundedTilt
