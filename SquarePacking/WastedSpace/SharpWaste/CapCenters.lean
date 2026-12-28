module

public import SquarePacking.WastedSpace.SharpWaste.Centers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring the tilt band to the reference angle

A single exceptional set rules out gaps and large smoothing errors
at every clipping threshold. The band can be tested on the smoothed
vector or directly on a center tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The exception cost is independent of the cap, even for very small tolerances. -/
theorem packing_cap_estimate :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {t : ℝ}, 0 < t → let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (P.waste + C * P.waste / t) ∧
        ∀ z ∉ S, (∃ i, z ∈ (tile i).closedTile) ∧
          ∀ i, z ∈ (tile i).closedTile → ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
          ‖capField tile δ z - capVector δ (tile i)‖ ≤ t := by
  obtain ⟨A, hA, est⟩ := exists_capField_error
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨A * b + 1, by positivity, ?_⟩
  intro n L P hL t ht tile
  let U := (⋃ i, (tile i).closedTile)ᶜ
  have vol : volume U = ENNReal.ofReal P.waste := P.volume_pinwheelCompletion_uncovered hL
  have hE := P.waste_nonneg hL hL
  obtain ⟨hi, mass⟩ := integral_wasteAt tile (vol.trans_ne ENNReal.ofReal_ne_top)
  change (∫ p, wasteAt tile p) = b * (volume U).toReal at mass
  rw [vol, ENNReal.toReal_ofReal hE] at mass
  obtain ⟨S, ms, size, good⟩ := discard_large_cost ((hi.const_mul A).div_const t)
    (fun p => div_nonneg (mul_nonneg hA.le (wasteAt_nonneg tile p)) ht.le)
  refine ⟨toMeasurable volume U ∪ S, (measurableSet_toMeasurable _ _).union ms,
    (measure_union_le _ _).trans ?_, ?_⟩
  · rw [measure_toMeasurable, vol, ENNReal.ofReal_add hE (by positivity)]
    refine add_le_add le_rfl (size.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [integral_div, integral_const_mul, mass, ← mul_assoc]
    gcongr
    linarith
  · intro z hz
    have hz' : z ∉ U := fun h => hz (Or.inl (subset_toMeasurable volume U h))
    have low : A * wasteAt tile z ≤ t := (div_le_one ht).mp (good z (fun h => hz (Or.inr h)))
    exact ⟨mem_iUnion.mp (not_not.mp hz'), fun i hi _ hp hs =>
      (est tile (P.pinwheelCompletion_disjoint hL hL) hp hs i z hi).trans low⟩

/-- With lower band edge 3αe, allow αe/2 for each of the smoothing and center errors. -/
theorem cap_band {α e T δ g : ℝ} (hp : 0 < α) (he : 0 < e) (hs : δ ≤ Real.pi / 8)
    (room : (T + α) * e ≤ δ / 2) (q : UnitSquare)
    (lo : 3 * α * e ≤ g) (hi : g ≤ T * e)
    (err : |g - min q.inclination δ| ≤ α * e / 2) :
    5 * (α * e) / 2 ≤ q.inclination ∧ q.inclination ≤ T * e + α * e / 2 ∧
    q.inclination ≤ δ / 2 ∧ q.inclination ≤ Real.pi / 16 := by
  have pos := mul_pos hp he
  obtain ⟨a, b⟩ := abs_le.mp err
  have lt : min q.inclination δ < δ := by linarith
  have low := (min_lt_iff.mp lt).resolve_right (lt_irrefl _)
  rw [min_eq_left low.le] at a b
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem reference_sine_band {α e T β : ℝ} (hp : 0 < α) (he : 0 < e) (q : UnitSquare)
    (lo : 5 * (α * e) / 2 ≤ q.inclination) (hi : q.inclination ≤ T * e + α * e / 2)
    (small : q.inclination ≤ Real.pi / 16) (err : |q.signedAngle - β| ≤ α * e / 2) :
    α * e ≤ |Real.sin β| ∧ |Real.sin β| ≤ 2 * T * e := by
  have d := (abs_abs_sub_abs_le_abs_sub q.signedAngle β).trans err
  rw [q.abs_signedAngle] at d
  obtain ⟨a, b⟩ := abs_le.mp d
  have low : 2 * (α * e) ≤ |β| := by linarith
  have high : |β| ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨?_, Real.abs_sin_le_abs.trans (by linarith [mul_pos hp he])⟩
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |β| ≤ Real.pi)]
  apply le_trans _ (Real.mul_le_sin (abs_nonneg _) high)
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith [mul_le_mul_of_nonneg_left Real.pi_le_four (mul_pos hp he).le]

end SquarePacking.WastedSpace.SharpWaste
