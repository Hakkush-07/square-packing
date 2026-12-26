module

public import SquarePacking.WastedSpace.GridThreshold.Tests
public import SquarePacking.WastedSpace.GridThreshold.FourierCells
public import SquarePacking.WastedSpace.GridThreshold.SmoothedDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal Fourier estimate for the grid cutoff

The smoothed phase predicts the mode at each tile centre. Combine this
prediction with the derivative bounds to control the full phase error.
Cell cancellation then gives `GridCutoffFourierBound` with a uniform
coefficient on the off-slit waste term.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

open Fourier MeasureTheory in
/-- Existence of the smooth phase from Sections 3–5, at the error scale
needed in the diagonal test. Its incoming value is one in both directions. -/
def GridCutoffPhaseBound : Prop :=
  ∃ K₁ : ℝ, ∀ K ≥ K₁, ∃ F η : ℝ, 0 < F ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε), ∃ ψ : Point → ℂ, ContDiff ℝ 2 ψ ∧
      (∀ p, ‖ψ p‖ ≤ 1) ∧ (∃ S : ℝ, 0 ≤ S ∧ ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧
      Integrable (fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖) ∧
      gridPhaseError P K ε ψ ≤ F * (1 + P.waste + ε * P.waste ^ 2 +
        Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε)

open Fourier MeasureTheory in
/-- The derivative estimates for the actual mollified diagonal phase. The two
centre predictions, the incoming value and smoothness are established separately. -/
def GridSmoothedDerivativeBound : Prop :=
  ∃ K₁ : ℝ, ∀ K ≥ K₁, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε),
    let tile := P.pinwheelCompletion
    ∀ (s : TransportDirection → ℝ)
      (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * Real.sqrt ε)) (s d)),
      let ψ := gridSmoothedPhase tile ε F
      let mixed := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
      Integrable mixed ∧
        24 * (∫ p, mixed p) + (∑ i, gridCutoff K ε (P.tile i) *
          ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) ≤
        C * (1 + P.waste + ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε)

theorem gridSmoothedDerivativeBound : GridSmoothedDerivativeBound := by
  refine ⟨1, fun K hK => ?_⟩
  obtain ⟨C, η, hC, hη, bound⟩ := exists_gridSmoothedPhase_derivative_bound
    (zero_lt_one.trans_le hK)
  refine ⟨C, η, hC, hη, ?_⟩
  intro k n ε _ _ he hes P tile s F ψ mixed
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  obtain ⟨hi, estimate⟩ := bound ha he hes P s F
  refine ⟨hi, estimate.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  linarith only [P.waste_nonneg ha ha]

open Fourier MeasureTheory in
theorem gridCutoffPhaseBound_of_derivatives (derivatives : GridSmoothedDerivativeBound) :
    GridCutoffPhaseBound := by
  obtain ⟨K₁, bounds⟩ := derivatives
  refine ⟨max 1 K₁, ?_⟩
  intro K hK
  have hpos : 0 < K := zero_lt_one.trans_le ((le_max_left ..).trans hK)
  obtain ⟨B, η₁, hB, h₁, centers⟩ := exists_gridSmoothedPhase_center_bound hpos
  obtain ⟨C, η₂, hC, h₂, grad⟩ := bounds K ((le_max_right ..).trans hK)
  refine ⟨C + B, min η₁ η₂, add_pos hC hB, lt_min h₁ h₂, ?_⟩
  intro k n ε hk hn he hes P
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  obtain ⟨s, F, smooth, norm, bounded, incoming, predict⟩ :=
    centers ha he (hes.trans (min_le_left ..)) P
  obtain ⟨hi, cost⟩ := grad hk hn he (hes.trans (min_le_right ..)) P s F
  let ψ := gridSmoothedPhase P.pinwheelCompletion ε F
  refine ⟨ψ, smooth, norm, bounded, incoming, hi, ?_⟩
  have split : gridPhaseError P K ε ψ =
      (24 * (∫ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖) +
        ∑ i, gridCutoff K ε (P.tile i) *
          ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) +
        ∑ i, gridCutoff K ε (P.tile i) * (P.tile i).inclination ^ 2 *
          ‖1 - centerMode (P.tile i) 1 1 * ∫ p in (P.tile i).closedTile, ψ p‖ := by
    simp only [gridPhaseError, diagonalPhaseError, mul_add, Finset.sum_add_distrib, mul_assoc,
      add_assoc]
  rw [split]
  apply (add_le_add cost predict).trans
  nlinarith only [mul_nonneg hB.le (P.waste_nonneg ha ha), hB.le]

theorem gridCutoffFourierBound_of_phase (phase : GridCutoffPhaseBound) :
    GridCutoffFourierBound := by
  obtain ⟨K₁, predict⟩ := phase
  obtain ⟨D, η₀, hD, h₀, bound⟩ := exists_gridCutoff_energy_of_phase
  refine ⟨2 * D, max K₁ AboveInt.slitThresholdConst, by positivity, ?_⟩
  intro K hK
  have cutK := (le_max_right ..).trans hK
  have hKp : 0 < K :=
    (by norm_num [AboveInt.slitThresholdConst] : 0 < AboveInt.slitThresholdConst).trans_le cutK
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by dsimp [R, AboveInt.slitThresholdConst]; positivity
  obtain ⟨F, η, hF, hη, phase⟩ := predict K ((le_max_left ..).trans hK)
  refine ⟨2 * F + 4, min (min η₀ η) (min (1 / 2) ((1 / 260) / R)), by positivity,
    lt_min (lt_min h₀ hη) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro k n ε hn he het P
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  have hk : 1 ≤ k := by
    by_contra! h
    have eq : k = 0 := by omega
    subst k
    have half : ε ≤ 1 / 2 := het.trans ((min_le_right ..).trans (min_le_left ..))
    have area := P.card_le_area ha ha
    simp only [Fintype.card_fin, Nat.cast_zero, zero_add] at area
    have hn' : 0 < n := by simpa using hn
    have low : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn')
    nlinarith only [area, low, mul_nonneg (sub_nonneg.mpr half) (show 0 ≤ ε + 1 / 2 by positivity)]
  have hcut : R * ε ≤ 1 / 260 := by
    rw [mul_comm, ← le_div_iff₀ hR]
    exact het.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨ψ, smooth, norm, grad, inc, int, cost⟩ := phase hk hn he
    (het.trans ((min_le_left ..).trans (min_le_right ..))) P
  have energy := bound cutK he (het.trans ((min_le_left ..).trans (min_le_left ..)))
    hcut hk P smooth norm grad inc int
  have e := P.waste_nonneg ha ha
  have y : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have t₁ : 0 ≤ ε * P.waste ^ 2 := by positivity
  have t₂ : 0 ≤ Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε := by positivity
  change _ ≤ 2 * D * AboveInt.nonSlitWaste P ε / (K * ε) + _
  rw [show 2 * D * AboveInt.nonSlitWaste P ε / (K * ε) =
    2 * (D / (K * ε) * AboveInt.nonSlitWaste P ε) by ring]
  nlinarith only [energy, cost, t₁, t₂]

end SquarePacking.WastedSpace
