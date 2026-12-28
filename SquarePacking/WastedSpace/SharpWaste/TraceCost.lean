module

public import SquarePacking.WastedSpace.SharpWaste.RowTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated cost of the center tilt

Using the error in the signed angle before taking absolute values
avoids paying a fixed error at every point of a band.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem magnitude_cost :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {r : ℝ}, 1 ≤ r → let tile := P.pinwheelCompletion
      ∃ D : Point → ℝ, Integrable D ∧ (∀ z, 0 ≤ D z) ∧
        (∫ z, D z) ≤ C * r * P.waste ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ z i, z ∈ (tile i).closedTile →
          (tile i).inclination ≤ δ / 2 →
          |‖capField tile δ z‖ - abs (referenceAngle tile z r)| ≤ D z := by
  obtain ⟨A, ha, angle⟩ := exists_center_error
  obtain ⟨B, hb, field⟩ := exists_capField_error
  let b := (diskArea 10).toReal
  have h : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨A + B * b, by positivity, ?_⟩
  intro n L P hl r hr tile
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hl
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hw := P.waste_nonneg hl hl
  obtain ⟨D, ii, nn, total, err⟩ := angle tile hd fin hr
  obtain ⟨iw, mass⟩ := integral_wasteAt tile fin
  rw [vol, ENNReal.toReal_ofReal hw] at total mass
  refine ⟨fun z => D z + B * wasteAt tile z, ii.add (iw.const_mul B),
    fun z => add_nonneg (nn z) (mul_nonneg hb.le (wasteAt_nonneg ..)), ?_, ?_⟩
  · rw [integral_add ii (iw.const_mul B), integral_const_mul, mass]
    have le := le_mul_of_one_le_left (mul_nonneg hb.le (mul_nonneg h hw)) hr
    exact (add_le_add total le).trans_eq (by ring)
  intro δ hp hs z i hi low
  have f := (abs_norm_sub_norm_le _ _).trans (field tile hd hp hs i z hi)
  rw [norm_capVector hp hs, min_eq_left (by linarith : (tile i).inclination ≤ δ)] at f
  have a := (abs_abs_sub_abs_le_abs_sub ..).trans ((err z i hi (by linarith)).1)
  rw [UnitSquare.abs_signedAngle] at a
  dsimp only
  rw [add_comm]
  exact (abs_sub_le _ (tile i).inclination _).trans (add_le_add f a)

theorem integrated_trace_cost {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {e M W : ℝ} (he : 0 < e) (hm : 0 < M) (hw : 0 ≤ W) :
    let tile := P.pinwheelCompletion
    let D := fun z => W * e * boxWaste tile z (100 * M / e)
    Integrable D ∧ (∀ z, 0 ≤ D z) ∧
      (∫ z, D z) = W * (200 * M) ^ 2 * (diskArea 10).toReal * P.waste / e := by
  intro tile D
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ii, mass⟩ := integral_boxWaste tile (vol.trans_ne ENNReal.ofReal_ne_top)
    (show 0 ≤ 100 * M / e by positivity)
  rw [vol, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at mass
  refine ⟨ii.const_mul _, fun z => mul_nonneg (by positivity) (boxWaste_nonneg ..), ?_⟩
  unfold D
  rw [integral_const_mul, mass]
  field_simp
  ring

end SquarePacking.WastedSpace.SharpWaste
