module

public import SquarePacking.WastedSpace.SharpWaste.MiddleScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform vertical flatness on straight columns

At any fixed tolerance the same set of columns works at every
height. The exceptional fraction is at most a constant times 1/x.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem middle_columns (M α : ℝ) (hm : 1 ≤ M) (ha : 0 < α) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧ ∀ {x : ℝ}, X ≤ x → ∀ {n : ℕ}
      (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ M * x ^ 18 →
      ∀ {δ : ℝ}, 1 / x ^ 7 ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (K * x ^ 29) ∧
        ∀ a ∈ Icc 0 (x ^ 30), a ∉ U → ∀ y ∈ Icc 0 (x ^ 30),
          verticalFlat P.pinwheelCompletion (1 / x ^ 12) α (a, y) := by
  obtain ⟨A, C, pa, pc, box⟩ := straight_boxes
  obtain ⟨D, pd, moment⟩ := straight_section_moments M hm
  obtain ⟨_, _, _, _, _, _, im⟩ := smoothed_moment_bound
  let T := 800 + 40000 * (1 + 2 * Real.pi * (C + 400))
  have pm : 0 < M := by linarith
  refine ⟨3 * A * M + 4 * D + 2, max 202 (T / (α * 10 ^ 2)), by positivity,
    le_trans (by norm_num) (le_max_left ..), ?_⟩
  intro x large n P he δ hh hs
  obtain ⟨big, scale⟩ := max_le_iff.mp large
  have hx : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have hl : 0 ≤ x ^ 30 := by positivity
  have hp : 0 < δ := by linarith [show 0 < 1 / x ^ 7 by positivity]
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let w := fun p => ‖capField P.pinwheelCompletion δ p‖ + |capVelocity P.pinwheelCompletion δ p|
  have iw : Integrable w := (im P hl he (by positivity) hp hs').1
  have mass : (∫ p, w p) ≤ D * x ^ 44 := by
    have b := @moment n (x ^ 2) (one_le_pow₀ hx)
    rw [show (x ^ 2) ^ 15 = x ^ 30 by rw [← pow_mul],
      show (x ^ 2) ^ 9 = x ^ 18 by rw [← pow_mul],
      show (x ^ 2) ^ 22 = x ^ 44 by rw [← pow_mul]] at b
    exact (b P he hp hs').1
  obtain ⟨U, mu, cost, good⟩ := box P hl hp hs iw (by positivity) (by positivity)
    (by positivity) (by positivity) hh (middle_room big)
  refine ⟨U, mu, cost.trans (ENNReal.ofReal_le_ofReal (middle_width pa hm pd hx he mass)), ?_⟩
  intro a aa out y yy
  obtain ⟨b, bound⟩ := good a aa out y yy
  refine ⟨b, (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans ((middle_error pc hx).trans ?_)⟩
  exact (div_le_iff₀ xp).mpr (by
    exact ((div_le_iff₀ (by positivity : 0 < α * 10 ^ 2)).mp scale).trans_eq (mul_comm ..))

end SquarePacking.WastedSpace.SharpWaste
