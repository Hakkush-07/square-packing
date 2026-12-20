module

public import SquarePacking.Fourier.DiagonalMoment
public import SquarePacking.Fourier.PhysicalMode
public import SquarePacking.Fourier.RealPackingMoments
public import SquarePacking.Fourier.DetectorSmoothing
public import SquarePacking.Transport.RealPrediction
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A diagonal moment estimate with separate angular and transport scales

The cutoff Λ selects the tiles. Any η giving the same weights may be used
in the boundary term. The velocity cutoff w and the phase rate cutoff Kτ may differ.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

private theorem diagonal_errors {τ Λ E K : ℝ} (ht : 0 < τ) (ht₁ : τ ≤ 1)
    (hΛ : 0 < Λ) (hΛτ : Λ ≤ τ) (hE : 1 ≤ E) (hK : 0 < K) :
    let T := 2 * E * Λ
    let R := E * τ
    let h := 1 / (E ^ 2 * τ)
    T * R * h + T ^ 2 * h * (1 + R / E) ≤ 10 * τ ∧
    E ^ 2 * (1 * Λ + K * R / E) +
      (K * R + 1 * (K * R) ^ 2 + K * R / (E * h)) +
      (Λ + K * R / E) / h ≤ (2 + 4 * K + K ^ 2) * (τ * E ^ 2) := by
  intro T R h
  have he : 0 < E := zero_lt_one.trans_le hE
  have hR : 0 < R := mul_pos he ht
  have hh : 0 < h := by dsimp [h]; positivity
  have ht₂ : τ ^ 2 ≤ τ := by nlinarith
  have e : E ≤ E ^ 2 := by nlinarith
  constructor
  · calc
      _ ≤ 2 * E * τ * R * h + (2 * E * τ) ^ 2 * h * (1 + R / E) := by
        dsimp only [T]; gcongr
      _ = 2 * τ + 4 * τ + 4 * τ ^ 2 := by dsimp [R, h]; field_simp; ring
      _ ≤ 10 * τ := by linarith
  · calc
      _ ≤ E ^ 2 * (1 * τ + K * R / E) +
          (K * R + 1 * (K * R) ^ 2 + K * R / (E * h)) +
          (τ + K * R / E) / h := by gcongr
      _ = E ^ 2 * (τ + K * τ + K ^ 2 * τ ^ 2 + 2 * K * τ ^ 2 + τ ^ 2) +
          K * τ * E := by dsimp [R, h]; field_simp; ring
      _ ≤ E ^ 2 * (τ + K * τ + K ^ 2 * τ + 2 * K * τ + τ) + K * τ * E ^ 2 := by
        gcongr
      _ = _ := by ring

/-- Bound small-angle energy by a smoothed moment and the errors of the
two flow predictions. The coefficient of the latter is absolute. -/
theorem exists_diagonal_at_scales (K : ℝ) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b),
      1 ≤ a → 1 ≤ b → 1 ≤ P.waste → ∀ {τ Λ η U V : ℝ}, 0 < Λ → Λ ≤ τ →
      τ ≤ 1 / 16 → 4 * K * τ ≤ 1 → 2 * Λ ≤ slopeCutoffAngle → 0 < η → η ≤ 1 →
      (∀ i, saturationBump ((P.tile i).inclination / η) =
        saturationBump ((P.tile i).inclination / Λ)) → 0 ≤ U → 0 ≤ V →
      ∀ {w : ℝ}, 0 < w → 2 * w ≤ 1 / 2 →
      let E := P.waste
      let tile := P.pinwheelCompletion
      let T := 2 * E * Λ
      (∃ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile w) (s d))
        (G : Set Point),
        (∀ d : TransportDirection, d.ExteriorSection tile (s d)) ∧ MeasurableSet G ∧
        (∫⁻ p in Gᶜ, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal U ∧
        ∀ d : TransportDirection,
          (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity T p) *
            ‖d.phase tile (d.scaledSection (E ^ 2) p) -
              (F d).scaledPackingPhase d tile (K * τ) (E ^ 2) p‖ₑ) ≤ ENNReal.ofReal V) →
      P.smallAngleEnergy Λ ≤ C * (E / η + τ * E ^ 2) + 2 * (V + 2 * U) * E ^ 2 := by
  obtain ⟨A, hA, translation⟩ := exists_packing_phase_translation_at_scales.{0} K hK
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨S, hS, D, hD, derivatives⟩ := exists_mollified_packing_mode_bounds_at_scales
  obtain ⟨G, hG, moment⟩ := Fourier.exists_real_mode_bound_with_cutoff
  let W := 4 * Real.pi * N + 10 * A
  let J := 260 * N + 8 * D * (2 + 4 * K + K ^ 2)
  let C := G * (1 + S) + J + 2 * W
  have hW : 0 < W := by dsimp [W]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a b n P ha hb hE τ Λ η U V hΛ hΛτ ht16 hKτ hc hη hη₁ same hU hV w hw hw' E tile T pred
  have ht := hΛ.trans_le hΛτ
  let R := E * τ
  let h := 1 / (E ^ 2 * τ)
  let r := K * (R / E)
  let Q := P.realCompletion (zero_le_one.trans ha) (zero_le_one.trans hb)
  have he : 0 < E := zero_lt_one.trans_le hE
  have hL : 0 < E ^ 2 := sq_pos_of_pos he
  have hT : 0 < T := by dsimp [T]; positivity
  have hR : 0 < R := mul_pos he ht
  have hh : 0 < h := by dsimp [h]; positivity
  have hrE : R / E = τ := by dsimp [R]; field_simp
  have htE : T / E = 2 * Λ := by dsimp [T]; field_simp
  have ht₁ : τ ≤ 1 := ht16.trans (by norm_num)
  have hcut : T / E ≤ slopeCutoffAngle := htE.trans_le hc
  have hsmall : 2 * (K * R) / E ≤ 1 / 2 := by
    rw [show 2 * (K * R) / E = 2 * K * (R / E) by ring, hrE]; linarith
  have hsmall' : 2 * r ≤ 1 / 2 := by simpa only [r, mul_div_assoc] using hsmall
  have hr : 0 < r := mul_pos hK (div_pos hR he)
  have hwidth : 1 ≤ E ^ 2 * h := by
    dsimp [h]; rw [show E ^ 2 * (1 / (E ^ 2 * τ)) = 1 / τ by field_simp]
    exact (one_le_div ht).mpr ht₁
  rw [← hrE] at pred
  obtain ⟨s, F, goodSet, ext, mg, bad, good⟩ := pred
  let Z (p : Point) := ((F .horizontal).scaledPackingPhase .horizontal Q.tiles r (E ^ 2) p,
    (F .vertical).scaledPackingPhase .vertical Q.tiles r (E ^ 2) p)
  have mz (d : TransportDirection) := (F d).measurable_scaledPackingPhase d Q.tiles Q.disjoint
    hr (show 2 * r < Real.pi / 2 by linarith [Real.pi_gt_three]) (E ^ 2)
  have mZ : Measurable Z := (mz .horizontal).prodMk (mz .vertical)
  have hZ (p : Point) : ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1 := ⟨norm_gridPhase _, norm_gridPhase _⟩
  let κ := Fourier.detectorMollifier h
  obtain ⟨prob, supp⟩ := Fourier.detectorMollifier_probability hh
  let : IsProbabilityMeasure κ := prob
  let ν := P.cutoffPhaseMeasure Λ
  let : IsFiniteMeasure ν := ⟨(P.mass_cutoffPhaseMeasure_le _ he).trans_lt ENNReal.ofReal_lt_top⟩
  have henergy : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ P.waste := zero_le_one.trans hE
  have energy := coarse (Fin n) P (zero_le_one.trans ha) (zero_le_one.trans hb)
  have mass : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal N := by
    rw [P.lintegral_normalizedDensity T he]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL).mpr ((P.smallAngleEnergy_le _).trans energy))
  obtain ⟨shiftCost, derivCost⟩ := diagonal_errors ht ht₁ hΛ hΛτ hE hK
  have err (d : TransportDirection) (e : Point) (hx : |e.1| ≤ h) (hy : |e.2| ≤ h) :
      (∫⁻ q, ‖d.component q.2 - d.component (Z (q.1 + e))‖ₑ ∂ν) ≤
        ENNReal.ofReal (W * τ + (V + 2 * U)) := by
    let z := (F d).scaledPackingPhase d Q.tiles r (E ^ 2)
    have component (p : Point) : d.component (Z p) = z p := by cases d <;> rfl
    simp only [component]
    have center := P.centerPhase_error_integral Q d (div_nonneg hT.le he.le) hcut
      (mz d) (fun _ => norm_gridPhase _) mg bad (good d) mass
    have step := translation (Fin n) P Q T R he hT.le hR (hsmall'.trans (by norm_num))
      hw (by linarith) d (F d) e hx hy
    apply (P.shifted_centerPhase_error d hΛ htE.ge (mz d) e center step).trans
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * (T / P.waste)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 2 * Real.pi * (T / E) * N + V + 2 * U +
      A * (T * R * h + T ^ 2 * h * (1 + R / E)) ≤ W * τ + (V + 2 * U)
    rw [htE]
    dsimp only [W]
    linarith only [mul_le_mul_of_nonneg_left hΛτ (show 0 ≤ Real.pi * N by positivity),
      mul_le_mul_of_nonneg_left shiftCost hA.le]
  have lower := Fourier.diagonal_mass_le_moment ν κ mZ hZ (P.ae_unit_centerPhase _) (B :=
    ENNReal.ofReal (W * τ + (V + 2 * U)) + ENNReal.ofReal (W * τ + (V + 2 * U))) (by
      filter_upwards [supp] with e he'
      rw [lintegral_add_left (f := fun q : Point × (ℂ × ℂ) => ‖q.2.1 - (Z (q.1 + e)).1‖ₑ)
        (measurable_snd.fst.sub ((mZ.comp (measurable_fst.add_const e)).fst)).eNorm]
      exact add_le_add (err .horizontal e he'.1 he'.2) (err .vertical e he'.1 he'.2))
  let ψ (p : Point) := Fourier.averagedInverseMode κ Z 1 1 ((E ^ 2)⁻¹ • p)
  have hs := derivatives P Q he hK hR hΛ.le hh hwidth hsmall hw hw' s F ext 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using hΛτ.trans ht₁)
  obtain ⟨smooth, dx, incoming, budget⟩ := hs
  let B := D * (E ^ 2 * (1 * Λ + K * R / E) +
    (K * R + 1 * (K * R) ^ 2 + K * R / (E * h)) + (Λ + K * R / E) / h)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have upper := moment P Q ha hb hE (m := 1) (n := 1) (M := 1) (ψ := ψ)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) hΛ
    (by simpa using hΛτ.trans ht16) hη hη₁ same hS hB smooth
    (fun p => Fourier.norm_averagedInverseMode_le κ hZ 1 1 _) dx incoming budget
  have ub : ‖P.cutoffModeMoment Λ 1 1 ψ‖ ≤
      G * (1 + S) * E / η + J * (τ * E ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at upper
    apply upper.trans
    calc
      _ ≤ G * (1 + S) * E / η + 260 * 1 * τ * (N * E ^ 2) +
          8 * (D * ((2 + 4 * K + K ^ 2) * (τ * E ^ 2))) := by dsimp only [B]; gcongr
      _ = _ := by dsimp [J]; ring
  have mainMass := P.smallPhaseMeasure_le_cutoff (T := E * Λ) hΛ
    (show E * Λ / E ≤ Λ by field_simp; rfl)
  have small := ((mainMass univ).trans lower)
  rw [P.mass_smallPhaseMeasure _ he, Fourier.translatedMoment_eq_packing P he κ mZ hZ,
    ← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg _)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at small
  change P.smallAngleEnergy (E * Λ / E) / E ^ 2 ≤
    (E ^ 2)⁻¹ * ‖P.cutoffModeMoment Λ 1 1 ψ‖ +
      (W * τ + (V + 2 * U) + (W * τ + (V + 2 * U))) at small
  rw [show E * Λ / E = Λ by field_simp] at small
  apply ((div_le_iff₀ hL).mp small).trans
  calc
    _ = (‖P.cutoffModeMoment Λ 1 1 ψ‖ + 2 * W * (τ * E ^ 2)) +
        2 * (V + 2 * U) * E ^ 2 := by field_simp; ring
    _ ≤ C * (E / η + τ * E ^ 2) + 2 * (V + 2 * U) * E ^ 2 := by
      apply add_le_add_left
      calc
        _ ≤ G * (1 + S) * E / η + J * (τ * E ^ 2) + 2 * W * (τ * E ^ 2) := by gcongr
        _ = G * (1 + S) * (E / η) + (J + 2 * W) * (τ * E ^ 2) := by ring
        _ ≤ C * (E / η) + C * (τ * E ^ 2) := by
          apply add_le_add <;> apply mul_le_mul_of_nonneg_right
          · dsimp [C]; linarith
          · positivity
          · dsimp [C]; linarith [mul_nonneg hG.le (show 0 ≤ 1 + S by linarith)]
          · positivity
        _ = C * (E / η + τ * E ^ 2) := (mul_add ..).symm

/-- Specialization with a common cutoff for the velocity and rate. -/
theorem exists_diagonal_estimate (K : ℝ) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b),
      1 ≤ a → 1 ≤ b → 1 ≤ P.waste → ∀ {τ Λ η U V : ℝ}, 0 < Λ → Λ ≤ τ →
      τ ≤ 1 / 16 → 4 * K * τ ≤ 1 → 2 * Λ ≤ slopeCutoffAngle → 0 < η → η ≤ 1 →
      (∀ i, saturationBump ((P.tile i).inclination / η) =
        saturationBump ((P.tile i).inclination / Λ)) → 0 ≤ U → 0 ≤ V →
      let E := P.waste
      let tile := P.pinwheelCompletion
      let T := 2 * E * Λ
      (∃ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (K * τ)) (s d))
        (G : Set Point),
        (∀ d : TransportDirection, d.ExteriorSection tile (s d)) ∧ MeasurableSet G ∧
        (∫⁻ p in Gᶜ, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal U ∧
        ∀ d : TransportDirection,
          (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity T p) *
            ‖d.phase tile (d.scaledSection (E ^ 2) p) -
              (F d).scaledPackingPhase d tile (K * τ) (E ^ 2) p‖ₑ) ≤ ENNReal.ofReal V) →
      P.smallAngleEnergy Λ ≤ C * (E / η + τ * E ^ 2) + 2 * (V + 2 * U) * E ^ 2 := by
  obtain ⟨C,hC,estimate⟩ := exists_diagonal_at_scales K hK
  refine ⟨C,hC,?_⟩
  intro a b n P ha hb hE τ Λ η U V hΛ hΛτ ht hk hc hη hη₁ same hu hv
  exact estimate P ha hb hE hΛ hΛτ ht hk hc hη hη₁ same hu hv
    (mul_pos hK (hΛ.trans_le hΛτ)) (by linarith)

end SquarePacking
