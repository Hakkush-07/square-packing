module

public import SquarePacking.Fourier.DiagonalMoment
public import SquarePacking.Fourier.PhysicalMode
public import SquarePacking.Fourier.RealPackingMoments
public import SquarePacking.Fourier.DetectorSmoothing
public import SquarePacking.Transport.RealPrediction
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The single-mode small-angle estimate

The tile moment and the center-phase error use the same diagonal character
and the same convolution. In physical coordinates the angular cutoff is τ²,
the transport scale is proportional to τ, and the smoothing radius is 1/τ.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

private theorem diagonal_errors {τ E K : ℝ} (ht : 0 < τ) (ht₁ : τ ≤ 1)
    (hE : 1 ≤ E) (hK : 0 < K) :
    let T := 2 * E * τ ^ 2
    let R := E * τ
    let h := 1 / (E ^ 2 * τ)
    T * R * h + T ^ 2 * h * (1 + R / E) ≤ 10 * τ ∧
    E ^ 2 * (1 * τ ^ 2 + K * R / E) +
      (K * R + 1 * (K * R) ^ 2 + K * R / (E * h)) +
      (τ ^ 2 + K * R / E) / h ≤ (2 + 4 * K + K ^ 2) * (τ * E ^ 2) := by
  intro T R h
  have he : 0 < E := zero_lt_one.trans_le hE
  have powers (n : ℕ) : τ ^ (n + 1) ≤ τ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht₁)
  have e : E ≤ E ^ 2 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hE)]
  constructor
  · calc
      _ = 2 * τ ^ 2 + 4 * τ ^ 3 + 4 * τ ^ 4 := by dsimp [T, R, h]; field_simp; ring
      _ ≤ 2 * τ + 4 * τ + 4 * τ := by
        gcongr <;> first | exact powers 1 | exact powers 2 | exact powers 3
      _ = _ := by ring
  · calc
      _ = E ^ 2 * (τ ^ 2 + K * τ + K ^ 2 * τ ^ 2 + 2 * K * τ ^ 2 + τ ^ 3) +
          K * τ * E := by dsimp [R, h]; field_simp; ring
      _ ≤ E ^ 2 * (τ + K * τ + K ^ 2 * τ + 2 * K * τ + τ) + K * τ * E ^ 2 := by
        gcongr <;> first | exact powers 1 | exact powers 2
      _ = _ := by ring

/-- Both estimates refer to the same smoothed moment on the original packing. -/
private theorem exists_diagonal_energy_large :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b),
      1 ≤ a → 1 ≤ b → 1 ≤ P.waste → ∀ {τ : ℝ}, 0 < τ → τ ≤ δ →
      P.smallAngleEnergy (τ ^ 2) ≤ C * (P.waste / τ ^ 2 + τ * P.waste ^ 2) := by
  obtain ⟨U, K, η, hU, hK, hη, predict⟩ := exists_pinwheel_simultaneous_prediction.{0}
  obtain ⟨A, hA, translation⟩ := exists_packing_phase_translation_of_completion.{0} K hK
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨S, hS, D, hD, derivatives⟩ := exists_mollified_packing_mode_bounds
  obtain ⟨G, hG, moment⟩ := Fourier.exists_real_mode_bound_of_derivatives
  let V := 4 * Real.pi * N + 7 * U + 10 * A
  let J := 260 * N + 8 * D * (2 + 4 * K + K ^ 2)
  let C := G * (1 + S) + J + 2 * V
  let δ := min η (min (1 / (4 * K)) (min (slopeCutoffAngle / 2) (1 / 16)))
  have hV : 0 < V := by dsimp [V]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨C, by dsimp [C]; positivity, δ, lt_min hη (lt_min (by positivity)
    (lt_min (half_pos slopeCutoffAngle_pos) (by norm_num))), ?_⟩
  intro a b n P ha hb hE τ ht hδ
  let E := P.waste
  let T := 2 * E * τ ^ 2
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
  have htE : T / E = 2 * τ ^ 2 := by dsimp [T]; field_simp
  have htr : T / R = 2 * τ := by dsimp [T, R]; field_simp
  have hr₂ : R ^ 2 / E ^ 2 = τ ^ 2 := by dsimp [R]; field_simp
  have ht16 : τ ≤ 1 / 16 := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hδ).2).2).2
  have ht₁ : τ ≤ 1 := ht16.trans (by norm_num)
  have ht₂ : τ ^ 2 ≤ τ := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hcut : T / E ≤ slopeCutoffAngle := by
    rw [htE]; linarith [(le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hδ).2).2).1]
  have hsmall : 2 * (K * R) / E ≤ 1 / 2 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * K)).mp (le_min_iff.mp (le_min_iff.mp hδ).2).1
    rw [show 2 * (K * R) / E = 2 * K * (R / E) by ring, hrE]; linarith
  have hsmall' : 2 * r ≤ 1 / 2 := by simpa only [r, mul_div_assoc] using hsmall
  have hr : 0 < r := mul_pos hK (div_pos hR he)
  have hwidth : 1 ≤ E ^ 2 * h := by
    dsimp [h]; rw [show E ^ 2 * (1 / (E ^ 2 * τ)) = 1 / τ by field_simp]
    exact (one_le_div ht).mpr ht₁
  obtain ⟨s, F, goodSet, ext, mg, bad, good⟩ := predict (Fin n) P
    (zero_le_one.trans ha) (zero_le_one.trans hb) T R he hT.le hR (hrE ▸ (le_min_iff.mp hδ).1)
  let Z (p : Point) := ((F .horizontal).scaledPackingPhase .horizontal Q.tiles r (E ^ 2) p,
    (F .vertical).scaledPackingPhase .vertical Q.tiles r (E ^ 2) p)
  have mz (d : TransportDirection) := (F d).measurable_scaledPackingPhase d Q.tiles Q.disjoint
    hr (show 2 * r < Real.pi / 2 by linarith [Real.pi_gt_three]) (E ^ 2)
  have mZ : Measurable Z := (mz .horizontal).prodMk (mz .vertical)
  have hZ (p : Point) : ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1 := ⟨norm_gridPhase _, norm_gridPhase _⟩
  let κ := Fourier.detectorMollifier h
  obtain ⟨prob, supp⟩ := Fourier.detectorMollifier_probability hh
  let : IsProbabilityMeasure κ := prob
  let ν := P.cutoffPhaseMeasure (τ ^ 2)
  let : IsFiniteMeasure ν := ⟨(P.mass_cutoffPhaseMeasure_le _ he).trans_lt ENNReal.ofReal_lt_top⟩
  have henergy : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ P.waste := zero_le_one.trans hE
  have energy := coarse (Fin n) P (zero_le_one.trans ha) (zero_le_one.trans hb)
  have mass : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal N := by
    rw [P.lintegral_normalizedDensity T he]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL).mpr ((P.smallAngleEnergy_le _).trans energy))
  obtain ⟨shiftCost, derivCost⟩ := diagonal_errors ht ht₁ hE hK
  have err (d : TransportDirection) (e : Point) (hx : |e.1| ≤ h) (hy : |e.2| ≤ h) :
      (∫⁻ q, ‖d.component q.2 - d.component (Z (q.1 + e))‖ₑ ∂ν) ≤ ENNReal.ofReal (V * τ) := by
    let z := (F d).scaledPackingPhase d Q.tiles r (E ^ 2)
    have component (p : Point) : d.component (Z p) = z p := by cases d <;> rfl
    simp only [component]
    have center := P.centerPhase_error_integral Q d (div_nonneg hT.le he.le) hcut
      (mz d) (fun _ => norm_gridPhase _) mg bad (good d) mass
    have step := translation (Fin n) P Q T R he hT.le hR (hsmall'.trans (by norm_num))
      d (F d) e hx hy
    apply (P.shifted_centerPhase_error d (sq_pos_of_pos ht) htE.ge (mz d) e center step).trans
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * (T / P.waste)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 2 * Real.pi * (T / E) * N + U * (R ^ 2 / E ^ 2 + T / E) + 2 * (U * (T / R)) +
      A * (T * R * h + T ^ 2 * h * (1 + R / E)) ≤ V * τ
    rw [htE, hr₂, htr]
    calc
      _ ≤ 2 * Real.pi * (2 * τ) * N + U * (τ + 2 * τ) + 2 * (U * (2 * τ)) +
          A * (10 * τ) := by gcongr
      _ = V * τ := by dsimp [V]; ring
  have lower := Fourier.diagonal_mass_le_moment ν κ mZ hZ (P.ae_unit_centerPhase _) (B :=
    ENNReal.ofReal (V * τ) + ENNReal.ofReal (V * τ)) (by
      filter_upwards [supp] with e he'
      rw [lintegral_add_left (f := fun q : Point × (ℂ × ℂ) => ‖q.2.1 - (Z (q.1 + e)).1‖ₑ)
        (measurable_snd.fst.sub ((mZ.comp (measurable_fst.add_const e)).fst)).eNorm]
      exact add_le_add (err .horizontal e he'.1 he'.2) (err .vertical e he'.1 he'.2))
  let ψ (p : Point) := Fourier.averagedInverseMode κ Z 1 1 ((E ^ 2)⁻¹ • p)
  have hs := derivatives P Q he hK hR (sq_nonneg τ) hh hwidth hsmall s F ext 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using ht₂.trans ht₁)
  obtain ⟨smooth, dx, incoming, budget⟩ := hs
  let B := D * (E ^ 2 * (1 * τ ^ 2 + K * R / E) +
    (K * R + 1 * (K * R) ^ 2 + K * R / (E * h)) + (τ ^ 2 + K * R / E) / h)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have upper := moment P Q ha hb hE (m := 1) (n := 1) (M := 1) (ψ := ψ)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) (sq_pos_of_pos ht) (ht₂.trans ht₁)
    (by simpa using ht₂.trans ht16) hS hB smooth
    (fun p => Fourier.norm_averagedInverseMode_le κ hZ 1 1 _) dx incoming budget
  have ub : ‖P.cutoffModeMoment (τ ^ 2) 1 1 ψ‖ ≤
      G * (1 + S) * E / τ ^ 2 + J * (τ * E ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at upper
    apply upper.trans
    calc
      _ ≤ G * (1 + S) * E / τ ^ 2 + 260 * 1 * τ * (N * E ^ 2) +
          8 * (D * ((2 + 4 * K + K ^ 2) * (τ * E ^ 2))) := by dsimp only [B]; gcongr
      _ = _ := by dsimp [J]; ring
  have mainMass := P.smallPhaseMeasure_le_cutoff (T := E * τ ^ 2) (sq_pos_of_pos ht)
    (show E * τ ^ 2 / E ≤ τ ^ 2 by field_simp; rfl)
  have small := ((mainMass univ).trans lower)
  rw [P.mass_smallPhaseMeasure _ he, Fourier.translatedMoment_eq_packing P he κ mZ hZ,
    ← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    ← ENNReal.ofReal_add (mul_nonneg hV.le ht.le) (mul_nonneg hV.le ht.le),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg _)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at small
  change P.smallAngleEnergy (E * τ ^ 2 / E) / E ^ 2 ≤
    (E ^ 2)⁻¹ * ‖P.cutoffModeMoment (τ ^ 2) 1 1 ψ‖ + (V * τ + V * τ) at small
  rw [show E * τ ^ 2 / E = τ ^ 2 by field_simp] at small
  apply ((div_le_iff₀ hL).mp small).trans
  calc
    _ = ‖P.cutoffModeMoment (τ ^ 2) 1 1 ψ‖ + 2 * V * (τ * E ^ 2) := by field_simp; ring
    _ ≤ G * (1 + S) * E / τ ^ 2 + J * (τ * E ^ 2) + 2 * V * (τ * E ^ 2) := by gcongr
    _ = G * (1 + S) * (E / τ ^ 2) + (J + 2 * V) * (τ * E ^ 2) := by ring
    _ ≤ C * (E / τ ^ 2) + C * (τ * E ^ 2) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right
      · dsimp [C]; linarith
      · positivity
      · dsimp [C]; linarith [mul_nonneg hG.le (show 0 ≤ 1 + S by linarith)]
      · positivity
    _ = C * (E / τ ^ 2 + τ * E ^ 2) := (mul_add ..).symm

/-- Proposition 4 of the revised manuscript, uniformly for every positive real rectangle.
The estimate includes bounded waste, empty packings and arbitrarily thin rectangles. -/
theorem exists_diagonal_energy_bound :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 < b →
      ∀ (P : Packing (Fin n) a b) {τ : ℝ}, 0 < τ → τ ≤ δ →
      P.smallAngleEnergy (τ ^ 2) ≤ C * (1 + P.waste / τ ^ 2 + τ * P.waste ^ 2) := by
  obtain ⟨C, hC, δ, hδ, large⟩ := exists_diagonal_energy_large
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨S, hS, thin⟩ := exists_smallAngleEnergy_le_short_side.{0}
  let B := max N (max S C)
  have hb₁ : N ≤ B := le_max_left ..
  have hb₂ : S ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hb₃ : C ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hB := hN.trans_le hb₁
  refine ⟨B, hB, min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro a b n ha hb P τ ht htδ
  let E := P.waste
  have he : 0 ≤ E := P.waste_nonneg ha.le hb.le
  have ht' := htδ.trans (min_le_left ..)
  have hs : τ ^ 2 ≤ 1 := pow_le_one₀ ht.le ht'
  have hdiv : 0 ≤ E / τ ^ 2 := by positivity
  have hterm : 0 ≤ τ * E ^ 2 := by positivity
  change _ ≤ B * (1 + E / τ ^ 2 + τ * E ^ 2)
  by_cases hE : E ≤ 1
  · apply ((P.smallAngleEnergy_le _).trans (coarse _ P ha.le hb.le)).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ he hE (n := 2)) hN.le).trans
      (by rw [mul_one]; exact hb₁.trans (le_mul_of_one_le_right hB.le (by linarith)))
  by_cases hw : 1 ≤ min a b
  · apply (large P (hw.trans (min_le_left ..)) (hw.trans (min_le_right ..))
      (le_of_not_ge hE) ht (htδ.trans (min_le_right ..))).trans
    exact mul_le_mul hb₃ (by linarith) (add_nonneg hdiv hterm) hB.le
  · apply (thin _ P ha.le hb.le (sq_nonneg τ)).trans
    have hside : τ ^ 2 * (S * E) * min a b ≤ S * E := by
      calc
        _ ≤ 1 * (S * E) * 1 := by gcongr; exact le_of_not_ge hw
        _ = _ := by ring
    apply hside.trans
    apply mul_le_mul hb₂ _ he hB.le
    have hle : E ≤ E / τ ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht)).mpr
      (mul_le_of_le_one_right he hs)
    linarith

/-- Balancing the two error terms gives the cutoff and exponent for large waste. -/
theorem realRectangleRigidity_of_diagonal_energy {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (bound : ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 < b → ∀ (P : Packing (Fin n) a b) {τ : ℝ},
      0 < τ → τ ≤ δ →
      P.smallAngleEnergy (τ ^ 2) ≤ C * (1 + P.waste / τ ^ 2 + τ * P.waste ^ 2)) :
    ∃ A > (0 : ℝ), RealRectangleRigidity A := by
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  let A := max (N / δ) (3 * C)
  refine ⟨A, (div_pos hN hδ).trans_le (le_max_left ..), ?_⟩
  intro a b n ha hb P hE
  let E := P.waste
  let u := E ^ (1 / 3 : ℝ)
  have he : 0 < E := zero_lt_one.trans_le hE
  have hu : 0 < u := Real.rpow_pos_of_pos he _
  have hu₁ : 1 ≤ u := Real.one_le_rpow hE (by norm_num)
  have pow_u (n : ℕ) : u ^ n = E ^ ((1 / 3 : ℝ) * n) :=
    (Real.rpow_mul_natCast he.le ..).symm
  have cube : u ^ 3 = E := by simpa using pow_u 3
  have fifth : u ^ 5 = E ^ (5 / 3 : ℝ) := by
    rw [pow_u, show (1 / 3 : ℝ) * (5 : ℕ) = 5 / 3 by norm_num]
  have cut : E ^ (-(2 / 3) : ℝ) = (1 / u) ^ 2 := by
    rw [one_div, inv_pow, pow_u, ← Real.rpow_neg he.le]
    norm_num
  change P.smallAngleEnergy (E ^ (-(2 / 3) : ℝ)) ≤ A * E ^ (5 / 3 : ℝ)
  rw [← fifth]
  by_cases h : 1 / u ≤ δ
  · rw [cut]
    apply (bound ha hb P (one_div_pos.mpr hu) h).trans
    calc
      C * (1 + E / (1 / u) ^ 2 + (1 / u) * E ^ 2) = C * (1 + u ^ 5 + u ^ 5) := by
        rw [← cube]; field_simp
      _ ≤ (3 * C) * u ^ 5 := by
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hu₁ (n := 5)) hC.le]
      _ ≤ A * u ^ 5 := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · have hcut : u ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by
      have hh := (le_div_iff₀ hu).mp (le_of_not_ge h); linarith)
    apply ((P.smallAngleEnergy_le _).trans (coarse _ P ha.le hb.le)).trans
    calc
      N * E ^ 2 = (N * u) * u ^ 5 := by rw [← cube]; ring
      _ ≤ (N * (1 / δ)) * u ^ 5 := by gcongr
      _ ≤ A * u ^ 5 := mul_le_mul_of_nonneg_right
        (by simpa only [A, one_div, div_eq_mul_inv, one_mul] using (le_max_left (N / δ) (3 * C)))
        (by positivity)

end SquarePacking
