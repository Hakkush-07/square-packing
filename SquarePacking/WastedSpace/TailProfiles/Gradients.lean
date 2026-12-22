module

public import SquarePacking.WastedSpace.TailProfiles.Window
public import SquarePacking.WastedSpace.TailProfiles.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The product of the projected band and the secant variation -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Fourier

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem weighted {C : ℝ} (hC : 0 ≤ C) :
    ∃ D > (0 : ℝ), ∀ {a : ℝ} {N : ℕ} (P : Packing (Fin N) a a), 0 ≤ a → ∀ t : ℝ,
    let tile := P.pinwheelCompletion
    let Λ := t ^ 2
    let U := 2 * (projection P t / P.waste ^ 2) * variation P t
    let E := P.waste
    ∀ {R V : ℝ}, 0 < E → 0 ≤ R → 2 * V / E ≤ 1 / 2 → R / E ≤ 1 →
    let G := rescaleField E (E ^ 2) (averagedInclination tile)
    ∀ {f H : Point → ℝ}, RescaledFieldBounds C E R G f H V →
    (∫ p, ‖physicalGradient H p‖) ≤ variation P t →
    ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ H → HasCompactSupport H →
    ∀ (s : TransportDirection → ℝ) (F : (d : TransportDirection) →
      TransverseFlow (d.sectionVelocity f) (s d)) (m n : ℝ) {k : Point → ℂ}, Measurable k →
    let u := predictedMode F H m n
    let W (v : Point) := ∫⁻ p,
      ENNReal.ofReal (tileField tile (fun i => slope t (tile i).inclination) (E ^ 2 • p)) *
      ‖spatialConvolution (directional v u) k p‖ₑ
    let I := ∫⁻ z, ‖k z‖ₑ
    W (1, 0) ≤ ENNReal.ofReal (D * (|m| * Λ + |n| * U)) * I ∧
      W (0, 1) ≤ ENNReal.ofReal (D * (|n| * Λ + |m| * U)) * I := by
  let L := 2 * (C + C ^ 2) + 1
  let D := 1 + 2 * Real.pi * L
  have h₁ : 2 * (C + C ^ 2) ≤ L := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL : 0 ≤ L := zero_le_one.trans h₂
  have hD : 2 * Real.pi * L ≤ D := le_add_of_nonneg_left zero_le_one
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro a N P ha t tile Λ U E R V hE hR hsmall hRE G f H bounds hvar cf kf cH kH s F m n k mk
  have htile := P.pinwheelCompletion_disjoint ha ha
  have hΛ := sq_nonneg t
  have gp := projection_nonneg P t
  have vp := variation_nonneg P t
  have up : 0 ≤ U := by unfold U; positivity
  let w (p : Point) :=
    ENNReal.ofReal (tileField tile (fun i => slope t (tile i).inclination) (E ^ 2 • p))
  have mw : Measurable w := ((measurable_tileField tile htile _).comp
    (continuous_id.const_smul (E ^ 2)).measurable).ennreal_ofReal
  have own : 2 * Λ * (C + C / E * (C * R)) ≤ L * Λ := by
    calc
      _ = 2 * (C + C ^ 2 * (R / E)) * Λ := by ring
      _ ≤ 2 * (C + C ^ 2) * Λ := by
        gcongr
        exact mul_le_of_le_one_right (sq_nonneg _) hRE
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hΛ
  refine weighted_mode_of_grad hL hD hΛ up cf cH F m n mk mw own
    (le_mul_of_one_le_left up h₂) ?_
  intro d q k'
  have hk : Measurable k' := mk.eNorm
  obtain ⟨_, hown, _⟩ := predictedLift_derivative_bounds bounds hC hE hR hsmall
    (cf.of_le (by simp)) kf (cH.of_le (by simp)) kH s F
  have cb : ContDiff ℝ ∞ (d.sectionVelocity f) := by
    cases d with
    | vertical => exact cf.neg
    | horizontal => exact cf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have cr : ContDiff ℝ ∞ (d.sectionRate H) :=
    (cH.comp d.physical.toContinuousLinearEquiv.contDiff).neg.div_const 2
  have cp := (F d).contDiff_predictedLift cb cr
  have mq (v : Point) : Measurable (q v) := (((cp.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).comp d.physical.symm.continuous).abs.measurable.ennreal_ofReal
  obtain ⟨b, mb, ib, line⟩ := lines P ha t d (sq_pos_of_pos hE)
  let a' (y : ℝ) := ENNReal.ofReal 2 * b y
  have hw (p : Point) : w (d.physical p) ≤ ENNReal.ofReal (2 * Λ) ∧
      w (d.physical p) ≤ a' p.2 := by
    let z := E ^ 2 • d.physical p
    unfold w
    by_cases hi : ∃ i, z ∈ (tile i).openTile
    · obtain ⟨i, hi⟩ := hi
      rw [tileField_of_mem tile htile _ hi]
      have bound := ENNReal.ofReal_le_ofReal (slope_cap t (tile i).inclination).2
      refine ⟨bound, ?_⟩
      by_cases sel : selected t (tile i).inclination
      · apply bound.trans
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_right (line p i hi sel) _
      simp [slope, sel]
    · rw [tileField_of_outside tile _ (not_exists.mp hi)]
      simp
  have cap (p : Point) : w p ≤ ENNReal.ofReal (2 * Λ) := by
    simpa only [d.physical.apply_symm_apply] using (hw (d.physical.symm p)).1
  constructor
  · apply (lintegral_mono fun p => mul_le_mul_left (cap p) _).trans
    rw [lintegral_const_mul _ (measurable_lconvolution volume hk (mq _)),
      lconvolution_mass hk (mq _)]
    have ho : (∫⁻ p, q (0, 1) p) ≤ ENNReal.ofReal (C + (C / E) * (C * R)) := by
      rw [← d.lintegral_physical (q (0, 1))]
      simpa only [q, d.physical.symm_apply_apply] using hown d
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * Λ by positivity), mul_right_comm, mul_assoc]
    gcongr
  · have hq (y : ℝ) : (∫⁻ x : ℝ, q (1, 0) (d.physical (x, y))) ≤
        ENNReal.ofReal (variation P t) := by
      have rate :=
        (d.section_rate_integrals (cH.of_le (by simp)) kH (fun p => (bounds.secant_cap p).1)).2
      have est := ((F d).lintegral_transverse_predictedLift_le (cb.of_le (by simp))
        (cr.of_le (by simp)) y).trans (rate.trans (ENNReal.ofReal_le_ofReal hvar))
      simpa only [q, d.physical.symm_apply_apply, transverseDerivative] using est
    have ma : Measurable a' := measurable_const.mul mb
    have ia : (∫⁻ y, a' y) ≤ ENNReal.ofReal (2 * (projection P t / E ^ 2)) := by
      unfold a'
      rw [lintegral_const_mul _ mb,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_right ib _
    apply (d.section_product_le ma (measurable_lconvolution volume hk (mq _)) (fun p => (hw p).2)
      (lconvolution_line_le d hk (mq _) hq)).trans
    calc
      _ ≤ ENNReal.ofReal (2 * (projection P t / E ^ 2)) * ((∫⁻ z, k' z) *
          ENNReal.ofReal (variation P t)) := by gcongr
      _ = _ := by
        unfold U
        rw [ENNReal.ofReal_mul (show 0 ≤ 2 * (projection P t / P.waste ^ 2) by positivity),
          mul_assoc, mul_comm (∫⁻ z, k' z)]

end SquarePacking.WastedSpace.TailProfiles
