module

public import SquarePacking.WastedSpace.SharpWaste.Secant
public import SquarePacking.Transport.PhaseControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from the phase speed to the tile angles

The local error on tiles integrates against a fixed-radius waste kernel.
On gaps the uniform speed bound suffices.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {n : ℕ} {L τ : ℝ}

/-- Total amount by which the comparison field falls below the capped tile angles. -/
def missedTilt (P : Packing (Fin n) L L) (τ : ℝ) (g : Point → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (cappedTilt P τ p - g p)

@[simp] theorem missedTilt_self (P : Packing (Fin n) L L) (τ : ℝ) :
    missedTilt P τ (cappedTilt P τ) = 0 := by simp [missedTilt]

/-- Positive part of the excess over the quadratic comparison density. -/
def speedError (P : Packing (Fin n) L L) (τ : ℝ) (g : Point → ℝ) (p : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (gridPhaseSpeed P.pinwheelCompletion τ p) -
    ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2))

theorem measurable_speedError (P : Packing (Fin n) L L) (hL : 0 ≤ L) (ht : 0 ≤ τ)
    {g : Point → ℝ} (hg : Measurable g) : Measurable (speedError P τ g) :=
  (contDiff_gridPhaseSpeed _ (P.pinwheelCompletion_disjoint hL hL) ht).continuous.measurable
    |>.ennreal_ofReal.sub (((hg.pow_const 2).div_const _).ennreal_ofReal)

private theorem tilt_on_tile (P : Packing (Fin n) L L) (ht : 0 ≤ τ)
    {i} {p : Point} (hp : p ∈ (P.pinwheelCompletion i).openTile) :
    min (P.pinwheelCompletion i).inclination τ ≤ cappedTilt P τ p := by
  cases i with
  | inl j => exact (P.weightDensity_of_mem (fun u => min (P.tile u).inclination τ)
      (i := j) hp).symm.le
  | inr z =>
    rw [show (P.pinwheelCompletion (.inr z)).inclination = 0 from
      gridSquare_inclination (z.1.gridIndex z.2), min_eq_left ht]
    exact (cappedTilt_mem P ht p).1

/-- Any measurable field can replace the capped tilt at a cost proportional
to the cutoff times its integrated deficit. -/
theorem exists_speedError_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L τ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < τ → τ ≤ 1 / 2 → ∀ {g : Point → ℝ}, Measurable g →
      (∫⁻ p, speedError P τ g p) ≤ ENNReal.ofReal (C * τ * P.waste) +
        ENNReal.ofReal (2 * τ) * missedTilt P τ g := by
  obtain ⟨A, hA, bound⟩ := exists_speed_bound
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨A * b + 1, by positivity, ?_⟩
  intro n L τ P hL ht hs g hg
  let tile := P.pinwheelCompletion
  let U := (⋃ i, (tile i).closedTile)ᶜ
  let W (p : Point) := ENNReal.ofReal (A * τ) * localWaste U 10 p
  let G (p : Point) := ENNReal.ofReal τ * gapIndicator tile p
  let R (p : Point) := ENNReal.ofReal (2 * τ) * ENNReal.ofReal (cappedTilt P τ p - g p)
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hw := P.volume_pinwheelCompletion_uncovered hL
  have hE := P.waste_nonneg hL hL
  have hm : Measurable W := measurable_const.mul (measurable_localWaste U 10)
  have mR : Measurable R :=
    measurable_const.mul ((measurable_cappedTilt P τ).sub hg).ennreal_ofReal
  have point : ∀ᵐ p ∂volume, speedError P τ g p ≤ W p + G p + R p := by
    filter_upwards [ae_openTile_or_uncovered tile] with p hp
    rcases hp with ⟨i, hi⟩ | gap
    · have h := bound tile hd ht hs i p ((tile i).openTile_subset_closedTile hi)
      have den := one_le_denominator ht.le hs
      have inc := tilt_on_tile P ht.le hi
      have le := div_le_div_of_nonneg_right (pow_le_pow_left₀
        (le_min (tile i).inclination_nonneg ht.le) inc 2) (by linarith : 0 ≤ 2 - τ ^ 2)
      have q := (ENNReal.ofReal_le_ofReal le).trans (quadratic_transfer
        (cappedTilt_mem P ht.le p) hs (g p))
      have w : ENNReal.ofReal (A * τ * (localWaste U 10 p).toReal) = W p := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (localWaste_ne_top U 10 p)]
      unfold speedError
      rw [tsub_le_iff_right]
      apply ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le).trans
      apply (add_le_add q w.le).trans
      change ENNReal.ofReal _ + R p + W p ≤ _
      exact (show ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2)) + R p + W p =
        W p + R p + ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2)) by ac_rfl).le.trans
          (add_le_add (add_le_add le_self_add le_rfl) le_rfl)
    · have h : gridPhaseSpeed tile τ p ≤ τ := (le_abs_self _).trans
        ((abs_gridPhaseSpeed_le tile hd ht.le p).trans (by nlinarith))
      have he : G p = ENNReal.ofReal τ := by
        change ENNReal.ofReal τ * U.indicator (fun _ => 1) p = _
        rw [indicator_of_mem gap, mul_one]
      rw [he]
      exact (tsub_le_self.trans (ENNReal.ofReal_le_ofReal h)).trans
        ((le_add_self).trans le_self_add)
  have gap : ∫⁻ p, gapIndicator tile p = ENNReal.ofReal P.waste := by
    rw [gapIndicator, lintegral_indicator
      (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl]
    simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using hw
  apply (lintegral_mono_ae point).trans
  rw [lintegral_add_right _ mR, lintegral_add_left hm]
  dsimp only [W, G, R, missedTilt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_localWaste, gap,
    show volume U = ENNReal.ofReal P.waste from hw,
    ← ENNReal.ofReal_toReal (diskArea_ne_top 10),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by dsimp only [b]; exact le_of_eq (by ring))) le_rfl

end SquarePacking.WastedSpace.SharpWaste
