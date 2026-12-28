module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common tolerance for all selected windows

The small parameter is chosen after R, before the board. In
particular the test never divides by the individual budget β.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Tube

theorem tolerance {K J C A ρ η κ τ ξ R : ℝ} (hk : 0 < K) (hc : 0 < C) (ha : 0 < A)
    (acc : Accuracy τ ρ η κ) (pk : 0 < κ) (px : 0 < ξ) (pr : 0 < R) :
    ∃ h : ℝ, 0 < h ∧ ∀ {ι : Type} {tile : ι → UnitSquare}
      {δ β : ℝ} {Q : Tube tile δ} {q : ℂ}, 0 < δ →
      Q.Scaled q K J A ρ ξ R h β → Q.Small ρ η κ K J C A q := by
  let t := min (min (ρ ^ 3 / 2048) (ρ / 4)) (η / 128)
  let f := phaseFactor C R
  let c := 300 * (R + R * f + R ^ 2 + R)
  have pρ := acc.split
  have pη := acc.trim
  have pt : 0 < t := by unfold t; positivity
  have pf : 0 < f := by unfold f phaseFactor; positivity
  have pc : 0 < c := by unfold c; positivity
  let h := min 1 (min (t / R) (κ * (ρ * ξ / 4) / c))
  have ph : 0 < h := by unfold h; positivity
  refine ⟨h,ph,?_⟩
  intro ι tile δ β Q q hp S
  have uh : h ≤ 1 := min_le_left ..
  have ud := S.cap.trans uh
  have ub : β ≤ h := S.relative.trans (mul_le_of_le_one_right ph.le ud)
  have r1 : R * h ≤ t := (le_div_iff₀' pr).mp ((min_le_right ..).trans (min_le_left ..))
  have r2 : h * c ≤ κ * (ρ * ξ / 4) :=
    (le_div_iff₀ pc).mp ((min_le_right ..).trans (min_le_right ..))
  have h1 : t ≤ ρ ^ 3 / 2048 := (min_le_left ..).trans (min_le_left ..)
  have h2 : t ≤ ρ / 4 := (min_le_left ..).trans (min_le_right ..)
  have h3 : t ≤ η / 128 := min_le_right ..
  have h4 : t ≤ 1 / 4 := by linarith [acc.narrow,acc.small]
  have rb : R * β ≤ t * δ := by
    linarith only [mul_le_mul_of_nonneg_right r1 hp.le,mul_le_mul_of_nonneg_left S.relative pr.le]
  have small : R * β ≤ t := rb.trans (mul_le_of_le_one_right pt.le ud)
  have cap : R * β ≤ δ / 4 := by linarith only [rb,mul_le_mul_of_nonneg_right h4 hp.le]
  refine ⟨S.toBasic,S.unit,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [S.seedTilt,small,h1,pow_pos pρ 3]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [S.seedTilt,rb,mul_le_mul_of_nonneg_right h2 hp.le,mul_pos pρ hp]
  · linarith [S.run]
  · linarith [S.run]
  · linarith [S.localTilt]
  · linarith [S.localTilt]
  · linarith [S.phaseTilt]
  have nt := S.toBasic.tilt_nn hk
  rw [S.floorSize]
  apply affordable_of_bounds (by unfold rowError; positivity) S.weight.nonneg
    (by linarith [S.wide]) S.nn pr.le hp.le (mul_pos pf ph).le pr.le
    S.run S.slope (S.phase hc ha pr ph ud) S.normalized
  unfold c at r2
  linarith only [r2,mul_le_mul_of_nonneg_right S.weightChange pr.le,
    mul_le_mul_of_nonneg_right S.cap pr.le,mul_le_mul_of_nonneg_left ub (sq_nonneg R)]

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
