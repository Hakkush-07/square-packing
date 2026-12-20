module

public import SquarePacking.Fourier.PackingMoments
public import SquarePacking.Fourier.RealPackingBackground

/-! # The smoothed detector on a real rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Fourier

/-- Bound an individual physical packing moment, before doing any frequency summation. -/
theorem exists_real_mode_bound_with_cutoff :
    ∃ K > (0 : ℝ), ∀ {a b : ℝ} {N : ℕ} (P : Packing (Fin N) a b)
      {ι : Type} (Q : P.PlaneCompletion ι), 1 ≤ a → 1 ≤ b → 1 ≤ P.waste →
      ∀ {m n : ℤ} {M Λ η S B : ℝ} {ψ : Point → ℂ}, m ≠ 0 → n ≠ 0 →
      |(m : ℝ)| ≤ M → |(n : ℝ)| ≤ M → 0 < Λ → M * Λ ≤ 1 / 16 →
      0 < η → η ≤ 1 →
      (∀ i, saturationBump ((P.tile i).inclination / η) =
        saturationBump ((P.tile i).inclination / Λ)) →
      0 ≤ S → 0 ≤ B → ContDiff ℝ 2 ψ → (∀ p, ‖ψ p‖ ≤ 1) →
      (∀ p, ‖directional (1, 0) ψ p‖ ≤ S) →
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) →
      ENNReal.ofReal (1 / (|(m : ℝ)| * |(n : ℝ)|)) *
        (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) +
        (∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
          (truncatedInclination Q.tiles 1 Λ p) ψ p)) ≤ ENNReal.ofReal B →
      ‖P.cutoffModeMoment Λ m n ψ‖ₑ ≤ ENNReal.ofReal
        (K * (1 + S) * P.waste / η + 260 * M * Λ * P.angularEnergy + 8 * B) := by
  obtain ⟨K, hK, background⟩ := exists_real_packing_background_bound.{0}
  refine ⟨K, hK, ?_⟩
  intro a b N P ι Q ha hb hE m n M Λ η S B ψ hm₀ hn₀ hmM hnM hΛ hcut hη hη₁ same hS hB
    cs bound hx inc cost
  let V := K * (1 + S) * P.waste / η
  let A := 260 * M * Λ * P.angularEnergy
  have hM := (abs_nonneg _).trans hmM
  have e₀ : 0 ≤ P.waste := zero_le_one.trans hE
  have ha' : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have v₀ : 0 ≤ V := by dsimp [V]; positivity
  have a₀ : 0 ≤ A := by dsimp [A]; positivity
  have bg := background _ P ha hb hE hm₀ hn₀ hη hη₁ hS cs bound hx inc
  simp_rw [same] at bg
  have total := packing_mode_of_background P Q hm₀ hn₀ hmM hnM hΛ hcut cs bound bg
  let q := 1 / (|(m : ℝ)| * |(n : ℝ)|)
  let mixed := ENNReal.ofReal q * ∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ
  let tiles := ∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
    (truncatedInclination Q.tiles 1 Λ p) ψ p)
  change mixed + tiles ≤ ENNReal.ofReal B at cost
  have eqn : ENNReal.ofReal (8 / (|(m : ℝ)| * |(n : ℝ)|)) = 8 * ENNReal.ofReal q := by
    rw [show 8 / (|(m : ℝ)| * |(n : ℝ)|) = 8 * q by dsimp [q]; ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
  rw [eqn, mul_assoc (8 : ℝ≥0∞)] at total
  change ‖P.cutoffModeMoment Λ m n ψ‖ₑ ≤ ENNReal.ofReal V + 8 * mixed + ENNReal.ofReal A + tiles
    at total
  apply total.trans
  calc
    _ ≤ ENNReal.ofReal V + ENNReal.ofReal A + 8 * (mixed + tiles) := by
      rw [mul_add]
      calc
        _ = ENNReal.ofReal V + ENNReal.ofReal A + (8 * mixed + 1 * tiles) := by simp; ac_rfl
        _ ≤ _ := by gcongr; norm_num
    _ ≤ _ := (add_le_add le_rfl (mul_le_mul_right cost _)).trans_eq (by
      rw [← ENNReal.ofReal_add v₀ a₀, ← ENNReal.ofReal_ofNat (n := 8),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        ← ENNReal.ofReal_add (add_nonneg v₀ a₀) (by positivity)])

/-- In the unrestricted estimate the two cutoffs coincide. -/
theorem exists_real_mode_bound_of_derivatives :
    ∃ K > (0 : ℝ), ∀ {a b : ℝ} {N : ℕ} (P : Packing (Fin N) a b)
      {ι : Type} (Q : P.PlaneCompletion ι), 1 ≤ a → 1 ≤ b → 1 ≤ P.waste →
      ∀ {m n : ℤ} {M Λ S B : ℝ} {ψ : Point → ℂ}, m ≠ 0 → n ≠ 0 →
      |(m : ℝ)| ≤ M → |(n : ℝ)| ≤ M → 0 < Λ → Λ ≤ 1 → M * Λ ≤ 1 / 16 →
      0 ≤ S → 0 ≤ B → ContDiff ℝ 2 ψ → (∀ p, ‖ψ p‖ ≤ 1) →
      (∀ p, ‖directional (1, 0) ψ p‖ ≤ S) →
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) →
      ENNReal.ofReal (1 / (|(m : ℝ)| * |(n : ℝ)|)) *
        (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) +
        (∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
          (truncatedInclination Q.tiles 1 Λ p) ψ p)) ≤ ENNReal.ofReal B →
      ‖P.cutoffModeMoment Λ m n ψ‖ₑ ≤ ENNReal.ofReal
        (K * (1 + S) * P.waste / Λ + 260 * M * Λ * P.angularEnergy + 8 * B) := by
  obtain ⟨K,hK,bound⟩ := exists_real_mode_bound_with_cutoff
  refine ⟨K,hK,?_⟩
  intro a b n P ι Q ha hb he m l M Λ S B ψ hm hl hmM hlM hΛ hu hcut
  exact bound P Q ha hb he hm hl hmM hlM hΛ hcut hΛ hu (fun _ => rfl)

theorem exists_real_detector_bound_of_derivatives :
    ∃ K > (0 : ℝ), ∀ {a b : ℝ} {N : ℕ} (P : Packing (Fin N) a b) {ι : Type}
      (Q : P.PlaneCompletion ι), 1 ≤ a → 1 ≤ b → 1 ≤ P.waste →
      ∀ (κ : Measure Point) [IsProbabilityMeasure κ] {Z : Point → ℂ × ℂ}, Measurable Z →
      (∀ p, ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1) →
      ∀ {M : ℕ} {Λ S B : ℝ}, 0 < M → 0 < Λ → Λ ≤ 1 → M * Λ ≤ 1 / 16 → 0 ≤ S → 0 ≤ B →
      (∀ m ∈ frequencies M, ∀ n ∈ frequencies M, m ≠ 0 → n ≠ 0 →
        let ψ (z : Point) := averagedInverseMode κ Z m n ((P.waste ^ 2)⁻¹ • z)
        ContDiff ℝ 2 ψ ∧ (∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
          (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧
          ENNReal.ofReal (1 / (|(m : ℝ)| * |(n : ℝ)|)) *
            (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) +
          (∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
            (truncatedInclination Q.tiles 1 Λ p) ψ p)) ≤ ENNReal.ofReal B) →
      (∫⁻ q, smoothedPhaseDetector κ M Z q ∂P.cutoffPhaseMeasure Λ) ≤
        ENNReal.ofReal ((2 / M) * (P.angularEnergy / P.waste ^ 2) +
          (K * (1 + S) * P.waste / Λ + 260 * M * Λ * P.angularEnergy + 8 * B) / P.waste ^ 2) := by
  obtain ⟨K, hK, moment⟩ := exists_real_mode_bound_of_derivatives
  refine ⟨K, hK, ?_⟩
  intro a b N P ι Q ha hb hE κ _ Z mZ hZ M Λ S B hM hΛ hΛ₁ hcut hS hB deriv
  let V := K * (1 + S) * P.waste / Λ
  let A := 260 * M * Λ * P.angularEnergy
  have e₀ := zero_le_one.trans hE
  have ha' : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have v₀ : 0 ≤ V := by dsimp [V]; positivity
  have a₀ : 0 ≤ A := by dsimp [A]; positivity
  apply detector_bound_of_cutoff_moments P κ mZ hZ (zero_lt_one.trans_le hE) hM
    (show 0 ≤ V + A + 8 * B by positivity)
  intro m hm n hn hm₀ hn₀ ψ
  obtain ⟨cs, hx, inc, cost⟩ := deriv m hm n hn hm₀ hn₀
  have bound (p : Point) : ‖ψ p‖ ≤ 1 := norm_averagedInverseMode_le κ hZ m n _
  exact moment P Q ha hb hE hm₀ hn₀ (abs_le_of_mem_frequencies hm) (abs_le_of_mem_frequencies hn)
    hΛ hΛ₁ hcut hS hB cs bound hx inc cost

end SquarePacking.Fourier
