module

public import SquarePacking.WastedSpace.GridThreshold.PhaseSpeed
public import SquarePacking.Fourier.DetectorMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp quadratic comparison for the capped speed

On large tilts the speed saturates. Below the cutoff the existing
local waste estimate compares it with the secant of the tile angle.
Both estimates retain the limiting factor of one half.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The actual tile inclination capped at `τ`, extended by zero outside tile interiors. -/
def cappedTilt {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (τ : ℝ) : Point → ℝ :=
  P.weightDensity (fun i => min (P.tile i).inclination τ)

theorem measurable_cappedTilt {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (τ : ℝ) :
    Measurable (cappedTilt P τ) := P.measurable_weightDensity _

theorem cappedTilt_mem {n : ℕ} {L τ : ℝ} (P : Packing (Fin n) L L) (ht : 0 ≤ τ) (p : Point) :
    cappedTilt P τ p ∈ Icc 0 τ := by
  unfold cappedTilt
  by_cases h : ∃ i, p ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := h
    rw [P.weightDensity_of_mem _ hi]
    exact ⟨le_min (P.tile i).inclination_nonneg ht, min_le_right ..⟩
  · rw [P.weightDensity_of_outside _ (not_exists.mp h)]
    exact ⟨le_rfl, ht⟩

theorem one_le_denominator {τ : ℝ} (ht : 0 ≤ τ) (h : τ ≤ 1 / 2) : 1 ≤ 2 - τ ^ 2 := by
  nlinarith

private theorem secant_bound {τ x : ℝ} (hx : 0 ≤ x) (h : x ≤ τ) (hs : τ ≤ 1 / 2) :
    1 / Real.cos x - 1 ≤ x ^ 2 / (2 - τ ^ 2) := by
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := x)
  have h₂ := pow_le_pow_left₀ hx h 2
  have h₃ := one_le_denominator (hx.trans h) hs
  have hc : 0 < Real.cos x := by linarith
  have eq : (1 / Real.cos x - 1) * (2 * Real.cos x) = 2 * (1 - Real.cos x) := by
    field_simp
  rw [le_div_iff₀ (by linarith : 0 < 2 - τ ^ 2)]
  have hn := sub_nonneg.mpr ((one_le_div hc).mpr (Real.cos_le_one x))
  apply (mul_le_mul_of_nonneg_left (show 2 - τ ^ 2 ≤ 2 * Real.cos x by linarith) hn).trans
  linarith

private theorem speed_max {ι : Type} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {τ : ℝ} (ht : 0 ≤ τ) (hs : τ ≤ 1 / 2) (p : Point) :
    gridPhaseSpeed tile τ p ≤ τ ^ 2 / (2 - τ ^ 2) := by
  let B := τ ^ 2 / (2 - τ ^ 2)
  have pos : 0 < 2 - τ ^ 2 := lt_of_lt_of_le one_pos (one_le_denominator ht hs)
  have hb : 0 ≤ B := div_nonneg (sq_nonneg _) pos.le
  let f := fun i => cappedSecant τ (tile i).inclination
  have bound (i) : |f i| ≤ B := by
    have hn := le_min (tile i).inclination_nonneg ht
    rw [abs_of_nonneg (cappedSecant_bounds (tile i) ht).1]
    exact (secant_bound hn (min_le_right ..) hs).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (min_le_right ..) 2) pos.le)
  apply (le_abs_self _).trans
  simpa [gridPhaseSpeed, f] using averagedTileField_error_le tile hd f hb
    bound p (v := 0) hb (fun i _ => by simpa using bound i)

/-- Quadratic upper bound on every closed tile, including tiles above the cutoff. -/
theorem exists_speed_bound :
    ∃ A > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → ∀ i p, p ∈ (tile i).closedTile →
      gridPhaseSpeed tile τ p ≤ (min (tile i).inclination τ) ^ 2 / (2 - τ ^ 2) +
        A * τ * (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal := by
  obtain ⟨A, hA, err⟩ := exists_gridPhaseSpeed_secant_error
  refine ⟨A, hA, ?_⟩
  intro ι tile hd τ ht hs i p hp
  rcases le_total (tile i).inclination τ with h | h
  · rw [min_eq_left h]
    have b := err tile hd (sq_pos_of_pos ht) (by nlinarith) i p hp
    rw [Real.sqrt_sq ht.le] at b
    linarith only [(abs_le.mp (b h)).2, secant_bound (tile i).inclination_nonneg h hs]
  · rw [min_eq_right h]
    exact (speed_max tile hd ht.le hs p).trans (le_add_of_nonneg_right (by positivity))

/-- Comparing with another field costs only the positive part of the missed tilt.
No upper bound on the comparison field is needed. -/
theorem quadratic_transfer {x τ : ℝ} (hx : x ∈ Icc 0 τ) (hs : τ ≤ 1 / 2) (y : ℝ) :
    ENNReal.ofReal (x ^ 2 / (2 - τ ^ 2)) ≤ ENNReal.ofReal (y ^ 2 / (2 - τ ^ 2)) +
      ENNReal.ofReal (2 * τ) * ENNReal.ofReal (x - y) := by
  have ht := hx.1.trans hx.2
  have hd := one_le_denominator ht hs
  have hd' : 0 < 2 - τ ^ 2 := by linarith
  rcases le_total x y with h | h
  · exact le_add_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 h 2) hd'.le))
  have inc := sub_nonneg.mpr h
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * τ),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hd']
  have aux := le_mul_of_one_le_right (show 0 ≤ 2 * τ * (x - y) by positivity) hd
  nlinarith only [aux, sq_nonneg (x - y), mul_le_mul_of_nonneg_right hx.2 inc]

end SquarePacking.WastedSpace.SharpWaste
