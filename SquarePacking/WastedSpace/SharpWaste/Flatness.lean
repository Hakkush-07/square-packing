module

public import SquarePacking.WastedSpace.SharpWaste.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase separation on tilt bands

The vertical phase has a quantitative oscillation on the smaller square
whenever the horizontal phase is flat on the larger one and the local
waste is small. The vertical comparison constant can be arbitrary.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- A simultaneous flatness obstruction for both kinds of tilt band. -/
theorem packing_phase_separation :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (A * M ^ 2 * P.waste / (α * e ^ 2)) ∧
        ∀ z ∉ S, ∀ {a T δ : ℝ}, 3 * α ≤ a → 0 < δ → δ ≤ Real.pi / 8 →
        (T + a / 3) * e ≤ δ / 2 →
        (‖capField tile δ z‖ ∈ Icc (a * e) (T * e) ∨
          ∃ i, z ∈ (tile i).closedTile ∧ (tile i).inclination ∈ Icc (a * e) (T * e)) →
        ∀ b c : ℂ,
        e ^ 2 * (∫ p in box z (10 * M / e), ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2 →
        e ^ 2 * (∫ p in box z (M / e), ‖verticalCharacter tile p - c‖) ≤ α * M ^ 2 →
        α ^ 2 ≤ C * M * boxWaste tile z (100 * M / e) := by
  obtain ⟨C, A, hc, ha, model⟩ := packing_affine_estimate
  refine ⟨A, 4 * C, ha, by positivity, ?_⟩
  intro n L P hL M e α hm he hu hα hα' tile
  obtain ⟨S, ms, size, applyModel⟩ := model P hL hm he hu hα hα'
  refine ⟨S, ms, size, ?_⟩
  intro z hz a T δ hlo hδ hs room band b c flat flat'
  obtain ⟨freq, _, _, fit⟩ := applyModel z hz hlo hδ hs room band
  obtain ⟨v, unit, _, area⟩ := fit b flat
  have fr := (mul_le_mul_of_nonneg_right (by linarith : α ≤ a / 3) he.le).trans freq.1
  have err := affine_flat_cost (P.pinwheelCompletion_disjoint hL hL) (profileFrame tile z M e)
    hm he hα hα' fr c flat' unit
  have m : 0 < M := by linarith
  have cost := err.trans area
  rw [← mul_div_assoc, le_div_iff₀ hα] at cost
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos m)).mp
  linarith only [cost]

/-- Oscillation about the center value, in physical coordinates. -/
def phaseSwing (H : Point → ℂ) (z : Point) (r : ℝ) : ℝ :=
  ∫ p in box z r, ‖H p - H z‖

theorem phaseSwing_nonneg (H : Point → ℂ) (z : Point) (r : ℝ) :
    0 ≤ phaseSwing H z r := integral_nonneg fun _ => norm_nonneg _

/-- At inclination in [u,4u], either the box has substantial waste or
one of the physical characters has substantial mean oscillation. -/
theorem packing_band_oscillation :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {u : ℝ}, 0 < u → u ≤ Real.pi / 80 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (A * P.waste / u ^ 2) ∧
        ∀ z ∉ S, ∀ i, z ∈ (P.tile i).openTile → (P.tile i).inclination ∈ Icc u (4 * u) →
        1 ≤ C * boxWaste tile z (1000 / u) + u ^ 2 *
          (phaseSwing (horizontalCharacter tile) z (100 / u) +
           phaseSwing (verticalCharacter tile) z (100 / u)) := by
  obtain ⟨A, C, ha, hc, est⟩ := packing_phase_separation
  refine ⟨400 * A, 160 * C, by positivity, by positivity, ?_⟩
  intro n L P hL u hu hs tile
  have hd := P.pinwheelCompletion_disjoint hL hL
  obtain ⟨S, ms, vol, good⟩ := est P hL (M := 10) (α := 1/4) (by norm_num)
    hu (by linarith [Real.pi_le_four]) (by norm_num) le_rfl
  refine ⟨S, ms, vol.trans_eq (congrArg ENNReal.ofReal (by ring)), ?_⟩
  intro z hz i hi htilt
  have band : ∃ j, z ∈ (tile j).closedTile ∧ (tile j).inclination ∈ Icc (1 * u) (4 * u) :=
    ⟨.inl i, (P.tile i).openTile_subset_closedTile hi, by rw [one_mul]; exact htilt⟩
  have obs := good z hz (by norm_num : 3 * (1 / 4 : ℝ) ≤ 1)
    (by positivity : 0 < Real.pi / 8) le_rfl (T := 4) (by linarith [Real.pi_pos])
    (Or.inr band) (horizontalCharacter tile z) (verticalCharacter tile z)
  let H := horizontalCharacter tile
  let V := verticalCharacter tile
  have n₁ := phaseSwing_nonneg H z (100 / u)
  have n₂ := phaseSwing_nonneg V z (100 / u)
  have hK := boxWaste_nonneg tile z (1000 / u)
  have mono : phaseSwing V z (10 / u) ≤ phaseSwing V z (100 / u) :=
    setIntegral_mono_set (integrableOn_vertical_distance hd _ _ _)
      (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall
        (box_mono z (div_le_div_of_nonneg_right (by norm_num) hu.le)))
  by_cases h : 1 ≤ u ^ 2 * (phaseSwing H z (100 / u) + phaseSwing V z (100 / u))
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  have a := mul_nonneg (sq_nonneg u) n₁
  have b := mul_nonneg (sq_nonneg u) n₂
  have step := obs (by
    rw [show (10 : ℝ) * 10 = 100 by norm_num]
    change u ^ 2 * phaseSwing H z (100 / u) ≤ _
    linarith) (by
    change u ^ 2 * phaseSwing V z (10 / u) ≤ _
    linarith [mul_le_mul_of_nonneg_left mono (sq_nonneg u)])
  rw [show (100 : ℝ) * 10 = 1000 by norm_num] at step
  exact le_add_of_le_of_nonneg (by linarith only [step])
    (mul_nonneg (sq_nonneg _) (add_nonneg n₁ n₂))

end SquarePacking.WastedSpace.SharpWaste
