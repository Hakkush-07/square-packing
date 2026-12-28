module

public import SquarePacking.WastedSpace.SharpWaste.ChordPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated jump cost on parallel lines

Charge at most two jumps of size two per line of the lateral projection.
This also bounds the cost at vertices and shared edges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def jumpCost (q : UnitSquare) : ℝ → ℝ := (sideShadow q).indicator fun _ => 4

theorem jumpCost_nonneg (q : UnitSquare) (x : ℝ) : 0 ≤ jumpCost q x :=
  indicator_nonneg (fun _ _ => by norm_num) _

theorem integrable_jumpCost (q : UnitSquare) : Integrable (jumpCost q) :=
  (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (volume_sideShadow q))).integrable_indicator (measurable_sideShadow q)

theorem integral_jumpCost_le (q : UnitSquare) : (∫ x, jumpCost q x) ≤ 8 * |q.angle| := by
  rw [jumpCost, integral_indicator (measurable_sideShadow q), setIntegral_const,
    measureReal_def, smul_eq_mul]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_sideShadow q)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith

/-- A monotone cost along the line. Its increments dominate every phase
difference after the continuous drift is removed. -/
theorem exists_jump_bound (q : UnitSquare) (x : ℝ) :
    ∃ J : ℝ → ℝ, (∀ t, 0 ≤ J t ∧ J t ≤ jumpCost q x) ∧
      ∀ u v, u ≤ v → ‖gridPhase (chordResidual q x v) -
        gridPhase (chordResidual q x u)‖ ≤ J v - J u := by
  by_cases h : x ∈ sideShadow q ∧ (chord q x).Nonempty
  · obtain ⟨a, b, hab, eq, _, _⟩ := chord_endpoints h.2
    refine ⟨fun t => if t ≤ a then 0 else if t < b then 2 else 4, ?_, ?_⟩
    · intro t
      rw [jumpCost, indicator_of_mem h.1]
      dsimp only
      split_ifs <;> norm_num
    intro u v huv
    have d (w z : ℝ) : ‖gridPhase w - gridPhase z‖ ≤ 2 :=
      (norm_sub_le ..).trans (by rw [norm_gridPhase, norm_gridPhase]; norm_num)
    rw [chordResidual_eq hab eq, chordResidual_eq hab eq]
    dsimp only
    split_ifs <;> first
      | solve | simp only [sub_self, norm_zero, le_refl]
      | solve | exfalso; linarith
      | apply (d _ _).trans; norm_num
  · have one (t) : gridPhase (chordResidual q x t) = 1 := by
      by_cases hx : x ∈ sideShadow q
      · rw [residual_of_empty (fun ht => h ⟨hx, ht⟩), gridPhase_zero]
      · exact residual_off_shadow hx t
    exact ⟨fun _ => 0, fun _ => ⟨le_rfl, jumpCost_nonneg q x⟩,
      fun u v _ => by simp only [one, sub_self, norm_zero, le_refl]⟩

end SquarePacking.WastedSpace.SharpWaste
