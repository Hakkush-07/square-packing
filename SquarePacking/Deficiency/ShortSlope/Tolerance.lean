module

public import SquarePacking.Deficiency.ShortSlope.Budget
public import SquarePacking.WastedSpace.SharpWaste.Charging.Tolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform scale for the short windows

Choose the tolerance before the packing, the grid offsets, the slab
centers and the endpoint that controls the tilt. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

theorem tolerance {ρ η κ ξ R X : ℝ} (pr : 0 < ρ) (pt : 0 < η)
    (pk : 0 < κ) (pf : 0 < ξ) (pR : 0 < R) (px : 0 < X) :
    ∃ e > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ β N K J : ℝ}
      {Q : Tube tile δ}, Q.Basic → 0 < δ → 0 ≤ β → 0 < K →
      δ ≤ e → β ≤ e * δ → ξ * β ≤ Q.floor →
      Q.L ≤ e → Q.D * Q.L ≤ R → Q.D * N ≤ e →
      Q.tilt K ≤ X * β → Q.tilt J ≤ X * β → rowError (Q.tilt K) ρ ≤ X * β →
      let B := rowError (Q.tilt K) ρ
      Small Q ρ η K J ∧ 2 * B ≤ 1 / 64 ∧
        4 * (12 * Q.L * B + 32 * B ^ 2 + 2 * heightError Q.D Q.L N R B) +
          2 * endpointError B Q.L δ ≤ κ * (ρ * Q.floor / 4) := by
  let t := min (min (ρ ^ 3 / 2048) (ρ / 4)) (min (η / 128) (1 / 128))
  let e := min 1 (min (t / X) (κ * (ρ * ξ / 4) / price R X))
  have ht : 0 < t := by unfold t; positivity
  have pc : 0 < price R X := by unfold price; positivity
  have pe : 0 < e := by unfold e; positivity
  refine ⟨e, pe, ?_⟩
  intro ι tile δ β N K J Q data hp nβ pK cap relative floor change shape osc seed localTilt run B
  have lim : δ ≤ 1 := cap.trans (min_le_left ..)
  have ub : β ≤ e := relative.trans (mul_le_of_le_one_right pe.le lim)
  have xe : X * e ≤ t := (le_div_iff₀' px).mp ((min_le_right ..).trans (min_le_left ..))
  have cost : e * price R X ≤ κ * (ρ * ξ / 4) :=
    (le_div_iff₀ pc).mp ((min_le_right ..).trans (min_le_right ..))
  have ⟨⟨s₁, s₂⟩, s₃, s₄⟩ : (t ≤ ρ ^ 3 / 2048 ∧ t ≤ ρ / 4) ∧
      t ≤ η / 128 ∧ t ≤ 1 / 128 := by
    simp only [← le_min_iff]
    exact le_rfl
  have size : X * β ≤ t := (mul_le_mul_of_nonneg_left ub px.le).trans xe
  have rel : X * β ≤ t * δ := by
    linarith only [mul_le_mul_of_nonneg_right xe hp.le, mul_le_mul_of_nonneg_left relative px.le]
  have angle : X * β ≤ δ / 128 := by
    linarith only [rel, mul_le_mul_of_nonneg_right s₄ hp.le]
  have bn : 0 ≤ B := by
    have nn := data.tilt_nn pK
    unfold B rowError
    positivity
  refine ⟨⟨data, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith only [seed, size, s₁, pow_pos pr 3]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [seed, rel, mul_le_mul_of_nonneg_right s₂ hp.le, mul_pos hp pr]
  · linarith only [run, size, s₃]
  · linarith only [run, angle, hp]
  · linarith only [localTilt, angle, hp]
  · linarith only [localTilt, size, s₃, pt]
  · linarith only [run, size, s₄]
  apply (cost_le pR.le px.le bn pe.le run ub cap change shape osc).trans
  linarith only [mul_le_mul_of_nonneg_right cost nβ,
    mul_le_mul_of_nonneg_left floor (mul_pos pk pr).le]

end SquarePacking.Deficiency.ShortSlope
