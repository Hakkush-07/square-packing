module

public import SquarePacking.WastedSpace.SharpWaste.PhysicalPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prediction on a tapered tilt band

Use the transport scale s on tiles of inclination up to 8s². Predict
either character once, then translate this prediction through any vector
in the test square. The cost in both cases is O(sE²).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem add_bad_set {ρ : Point → ℝ≥0∞} {G : Set Point} (mg : MeasurableSet G)
    {H Z : Point → ℂ} (nh : ∀ p, ‖H p‖ = 1) (nz : ∀ p, ‖Z p‖ = 1)
    {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (bad : (∫⁻ p in Gᶜ, ρ p) ≤ ENNReal.ofReal U)
    (good : (∫⁻ p in G, ρ p * ‖H p - Z p‖ₑ) ≤ ENNReal.ofReal V) :
    (∫⁻ p, ρ p * ‖H p - Z p‖ₑ) ≤ ENNReal.ofReal (V + 2 * U) := by
  rw [← lintegral_add_compl _ mg, ENNReal.ofReal_add hv (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  apply add_le_add good
  apply (lintegral_mono (g := fun p => 2 * ρ p) (fun p => ?_)).trans
  · rw [lintegral_const_mul' _ _ (by norm_num)]
    exact mul_le_mul_right bad _
  · rw [mul_comm, ← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact (norm_sub_le ..).trans_eq (by rw [nh, nz]; norm_num)

private theorem offset_bound {s E : ℝ} (he : 0 < E) {d : Point}
    (hd : ‖d‖ ≤ 100 / s ^ 2) :
    let v := (E ^ 2)⁻¹ • d
    |v.1| ≤ (E ^ 2)⁻¹ * (100 / s ^ 2) ∧ |v.2| ≤ (E ^ 2)⁻¹ * (100 / s ^ 2) := by
  intro v
  have bound : ‖v‖ ≤ (E ^ 2)⁻¹ * (100 / s ^ 2) := by
    rw [show v = (E ^ 2)⁻¹ • d from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  simpa [Prod.norm_def, max_le_iff] using bound

theorem taper_prediction :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < P.waste →
      ∀ {s : ℝ}, 0 < s → s ≤ δ → ∀ d : TransportDirection,
      let H := character P.pinwheelCompletion d
      ∃ Z : Point → ℂ, Measurable Z ∧ (∀ p, ‖Z p‖ = 1) ∧
        (∫ z, taper P (s ^ 2) z * ‖H z - Z z‖) ≤ C * s * P.waste ^ 2 ∧
        ∀ a : Point, ‖a‖ ≤ 100 / s ^ 2 →
          (∫ z, taper P (s ^ 2) z * ‖Z z - Z (z + a)‖) ≤ C * s * P.waste ^ 2 := by
  obtain ⟨U, K, η, hu, hk, hη, pred⟩ := exists_pinwheel_simultaneous_prediction.{0}
  obtain ⟨A, ha, translate⟩ := exists_packing_phase_translation_at_scales.{0} K hk
  let δ := min η (min 1 (min (1 / (4 * K)) (slopeCutoffAngle / 8)))
  let C := 25 * U + 13600 * A
  refine ⟨C, δ, by unfold C; positivity, by unfold δ; positivity [slopeCutoffAngle_pos],
    (min_le_right ..).trans (min_le_left ..), ?_⟩
  intro n L P hl he s hs hs' d H
  obtain ⟨hηs, hh⟩ := le_min_iff.mp hs'
  obtain ⟨hs1, hh⟩ := le_min_iff.mp hh
  obtain ⟨hr, hc⟩ := le_min_iff.mp hh
  let E := P.waste
  let R := E * s
  let T := E * (8 * s ^ 2)
  let r := K * (R / E)
  let tile := P.pinwheelCompletion
  have he' : 0 < E := he
  have hR : 0 < R := mul_pos he hs
  have hT : 0 < T := by unfold T; positivity
  have ht : T / E = 8 * s ^ 2 := by unfold T; field_simp
  have hte : T / R = 8 * s := by unfold T R; field_simp
  have hcheck : R / E = s := by unfold R; field_simp
  have hsq : R ^ 2 / E ^ 2 = s ^ 2 := by rw [← div_pow, hcheck]
  have small : 2 * r ≤ 1 := by
    unfold r
    rw [hcheck]
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * K)).mp hr]
  have hr' : 0 < r := mul_pos hk (div_pos hR he)
  have cut : 8 * s ^ 2 ≤ slopeCutoffAngle := by nlinarith
  obtain ⟨t, F, G, _, mg, bad, good⟩ :=
    pred (Fin n) P hl hl T R he hT.le hR (hcheck.trans_le hηs)
  let Y := (F d).scaledPackingPhase d tile r (E ^ 2)
  let Z := fun z : Point => Y ((E ^ 2)⁻¹ • z)
  have mz : Measurable Y := (F d).measurable_scaledPackingPhase d tile
    (P.pinwheelCompletion_disjoint hl hl) hr' (by linarith [Real.pi_gt_three]) _
  have eq (p : Point) : Z (E ^ 2 • p) = Y p := by
    unfold Z
    rw [inv_smul_smul₀ (by positivity)]
  have hc' : 0 < C := by unfold C; positivity
  refine ⟨Z,
    mz.comp (by fun_prop : Measurable (fun z : Point => (E ^ 2)⁻¹ • z)),
    fun _ => norm_gridPhase _, ?_, ?_⟩
  · let X := fun p => d.phase tile (d.scaledSection (E ^ 2) p)
    let ρ := fun p => ENNReal.ofReal (P.normalizedDensity T p)
    have cost := add_bad_set (ρ := ρ) mg (H := X) (Z := Y) (fun _ => norm_gridPhase _)
      (fun _ => norm_gridPhase _) (by positivity) (by positivity) bad (good d)
    apply (unscale_error he ht (f := fun z => ‖H z - Z z‖) (fun _ => norm_nonneg _)
      (D := fun p => X p - Y p) (fun p hp => ?_) (by positivity) cost).trans
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change U * (R ^ 2 / E ^ 2 + T / E) + 2 * (U * (T / R)) ≤ C * s
      rw [hsq, ht, hte]
      unfold C
      linarith only [mul_le_mul_of_nonneg_left (show s ^ 2 ≤ s by nlinarith) hu.le, mul_pos ha hs]
    · change ‖H (E ^ 2 • p) - Z (E ^ 2 • p)‖ = _
      rw [eq]
      exact congrArg (fun x => ‖x - Y p‖) (character_phase_eq hl cut d hp)
  · intro a h
    obtain ⟨hx, hy⟩ := offset_bound he h
    let b := (E ^ 2)⁻¹ • a
    have cost := translate (Fin n) P (P.realCompletion hl hl) T R he hT.le hR small
      hr' small d (F d) b hx hy
    apply (unscale_error he ht (f := fun z => ‖Z z - Z (z + a)‖) (fun _ => norm_nonneg _)
      (D := fun p => Y p - Y (p + b)) (fun p _ => ?_) (by positivity) cost).trans
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      let h := (E ^ 2)⁻¹ * (100 / s ^ 2)
      change A * (T * R * h + T ^ 2 * h * (1 + R / E)) ≤ C * s
      rw [hcheck, show T * R * h = 800 * s by unfold T R h; field_simp; ring,
        show T ^ 2 * h = 6400 * s ^ 2 by unfold T h; field_simp; ring]
      unfold C
      have sq := mul_le_mul_of_nonneg_right (show s ^ 2 ≤ s by nlinarith)
        (by positivity : 0 ≤ 1 + s)
      have cube := mul_le_mul_of_nonneg_left hs1 hs.le
      linarith only [mul_le_mul_of_nonneg_left sq ha.le, mul_le_mul_of_nonneg_left cube ha.le,
        mul_pos hu hs]
    · change ‖Z (E ^ 2 • p) - Z (E ^ 2 • p + a)‖ = _
      rw [show E ^ 2 • p + a = E ^ 2 • (p + b) by
        unfold b; rw [smul_add, smul_inv_smul₀ (by positivity)], eq, eq]

end SquarePacking.WastedSpace.SharpWaste
