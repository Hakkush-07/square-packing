module

public import SquarePacking.SquareCovering.Sharp.CapScale
public import SquarePacking.SquareCovering.Sharp.Flux
public import SquarePacking.SquareCovering.Lower.Energy
import Mathlib.Tactic.Linarith

/-! # Angle and normal flux estimates with the actual smoothed velocity -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ} {f : Point → ℝ}
  {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem cos_half (q : UnitSquare) : 1 / 2 ≤ Real.cos q.signedAngle := by
  have b := Real.one_sub_sq_div_two_le_cos (x := q.signedAngle)
  rw [← sq_abs, q.abs_signedAngle] at b
  linarith only [b, pow_le_one₀ q.inclination_nonneg (inclination_le_one q) (n := 2)]

theorem tan_bound (q : UnitSquare) : |Real.tan q.signedAngle| ≤ 2 * q.inclination := by
  have p : 0 < Real.cos q.signedAngle := by linarith only [cos_half q]
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos p, div_le_iff₀ p]
  have a : |Real.sin q.signedAngle| ≤ |q.signedAngle| := Real.abs_sin_le_abs
  rw [q.abs_signedAngle] at a
  linarith only [a, mul_le_mul_of_nonneg_left (cos_half q) q.inclination_nonneg]

/-- At low observed tilt even an uncapped inclination and tangent are
controlled. This is pointwise on closed tiles of the completed family. -/
theorem active_comparison (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty)
    (active : ‖vector t L δ p‖ ≤ δ / 4) :
    |‖vector t L δ p‖ - (complete t L i).inclination| ≤ 144 * f p ∧
    |speed t L δ p - Real.tan (complete t L i).signedAngle| ≤ 864 * f p := by
  have a := magnitude_error c hl h hp hs near
  have nn := h.nonneg p
  rcases le_total (complete t L i).inclination (δ / 2) with small | big
  · have b := speed_error c hl h hp hs near
    rw [slopeWeight_eq hp hs small] at b
    rw [min_eq_left (by linarith : (complete t L i).inclination ≤ δ)] at a
    exact ⟨by linarith only [a, nn], by linarith only [b, nn]⟩
  have high := large_inclination c hl h hp hs near active big
  constructor
  · rw [abs_le]
    constructor <;> linarith only [active, big, high, norm_nonneg (vector t L δ p)]
  · apply (abs_sub ..).trans
    linarith only [speed_bound t L hp p, tan_bound (complete t L i), high, big]

/-- The actual velocity is uniformly small, and remains controlled by
the observed magnitude with a local error even off the active set. -/
theorem speed_le (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (p : Point) :
    |speed t L δ p| ≤ 4 * ‖vector t L δ p‖ + 112 * f p := by
  obtain ⟨i, hi, _⟩ := c.label hl p
  have near := incident_near hi
  have a := (abs_le.mp (magnitude_error c hl h hp hs near)).1
  have b := speed_error c hl h hp hs near
  linarith only [a, b, slopeWeight_le_cap hp hs (complete t L i),
    abs_sub_abs_le_abs_sub (speed t L δ p) (slopeWeight δ (complete t L i))]

theorem active_flux :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      0 < δ → δ ≤ Real.pi / 8 → ∀ (d : TransportDirection) (C : Point → ℝ),
      (∀ p, C p ≤ 1) → (∀ p, C p ≠ 0 → ‖vector t L δ p‖ ≤ δ / 4) →
      ∑' i, (complete t L i).canonical.boundaryLIntegral
        (d.phaseEdgeFlux (complete t L i) C (speed t L δ)) ≤ B * ENNReal.ofReal (n - L ^ 2) := by
  obtain ⟨K, hk, control⟩ := mass_control
  refine ⟨4 * ENNReal.ofReal (2 * (864 * K)) * localCount 12,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (localCount_ne_top _), ?_⟩
  intro n t L δ c hl opt hp hs d C cap active
  rw [mul_assoc _ (localCount 12)]
  apply phase_flux c hl opt (by norm_num) (by positivity) d C _ cap
  intro i p hit nz
  rw [mul_assoc]
  exact (active_comparison c hl (control hl c) hp hs (incident_near hit) (active _ nz)).2

end SquarePacking.SquareCovering.Sharp
