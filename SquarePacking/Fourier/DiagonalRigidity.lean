module

public import SquarePacking.Fourier.DiagonalEstimate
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

/-- Both estimates refer to the same smoothed moment on the original packing. -/
private theorem exists_diagonal_energy_large :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ} (P : Packing (Fin n) a b),
      1 ≤ a → 1 ≤ b → 1 ≤ P.waste → ∀ {τ : ℝ}, 0 < τ → τ ≤ δ →
      P.smallAngleEnergy (τ ^ 2) ≤ C * (P.waste / τ ^ 2 + τ * P.waste ^ 2) := by
  obtain ⟨U, K, η, hU, hK, hη, predict⟩ := exists_pinwheel_simultaneous_prediction.{0}
  obtain ⟨C, hC, estimate⟩ := exists_diagonal_estimate K hK
  let δ := min η (min (1 / (4 * K)) (min (slopeCutoffAngle / 2) (1 / 16)))
  refine ⟨C + 14 * U, by positivity, δ, lt_min hη (lt_min (by positivity)
    (lt_min (half_pos slopeCutoffAngle_pos) (by norm_num))), ?_⟩
  intro a b n P ha hb hE τ ht hδ
  obtain ⟨hητ, hδ⟩ := le_min_iff.mp hδ
  obtain ⟨hk, hδ⟩ := le_min_iff.mp hδ
  obtain ⟨hc, ht16⟩ := le_min_iff.mp hδ
  have hKτ := (le_div_iff₀ (by positivity : 0 < 4 * K)).mp hk
  have ht₂ : τ ^ 2 ≤ τ := by nlinarith
  let E := P.waste
  let T := 2 * E * τ ^ 2
  let R := E * τ
  have he : 0 < E := zero_lt_one.trans_le hE
  have htE : T / E = 2 * τ ^ 2 := by dsimp [T]; field_simp
  have htr : T / R = 2 * τ := by dsimp [T, R]; field_simp
  have hrE : R / E = τ := by dsimp [R]; field_simp
  have hr₂ : R ^ 2 / E ^ 2 = τ ^ 2 := by dsimp [R]; field_simp
  have p := predict (Fin n) P (zero_le_one.trans ha) (zero_le_one.trans hb)
    T R he (by dsimp [T]; positivity) (mul_pos he ht) (hrE.trans_le hητ)
  have q := estimate P ha hb hE (sq_pos_of_pos ht) ht₂ ht16 (by linarith)
    (by linarith) (sq_pos_of_pos ht) (by linarith) (fun _ => rfl)
    (U := U * (T / R)) (V := U * (R ^ 2 / E ^ 2 + T / E))
    (by dsimp [R, T]; positivity) (by dsimp [R, T]; positivity)
  rw [show K * τ = K * (R / E) by rw [hrE]] at q
  have bound := q p
  rw [htE, htr, hr₂] at bound
  apply bound.trans
  change C * (E / τ ^ 2 + τ * E ^ 2) + _ ≤ (C + 14 * U) * (E / τ ^ 2 + τ * E ^ 2)
  linarith only [mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ U * E ^ 2 by positivity),
    show 0 ≤ U * (E / τ ^ 2) by positivity]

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
