module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform bounds at a fixed stage of the diagonal argument

R is allowed to depend on the stage, including the split threshold.
The single tolerance h controls inverse width, the two small cap
ratios, the weight increment and the normalized anchor error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Tube

variable {ι : Type} {tile : ι → UnitSquare}
    {δ ρ η κ τ K J C A ξ R h β : ℝ} {Q : Tube tile δ} {q : ℂ}

structure Scaled (Q : Tube tile δ) (q : ℂ) (K J A ρ ξ R h β : ℝ) : Prop extends Q.Basic where
  unit : ‖q‖ = 1
  floorSize : Q.floor = ξ * β
  nn : 0 ≤ β
  cap : δ ≤ h
  relative : β ≤ h * δ
  wideEnough : 1 ≤ h * Q.D
  weightChange : Q.L ≤ h
  normalized : Q.D * Q.L ≤ R
  span : Q.b - Q.a ≤ R * Q.D
  slope : Q.D * |Q.slope| ≤ R * β
  cost : Q.budget ≤ R * β
  seedTilt : Q.tilt K ≤ R * β
  localTilt : Q.tilt J ≤ R * β
  phaseTilt : Q.tilt A ≤ R * β
  run : rowError (Q.tilt K) ρ ≤ R * β
  fit : Q.phaseCost Q.anchor q ≤ h * Q.D * β

def phaseFactor (C R : ℝ) := 1 + C * R * (3 + 2 * Real.pi * R * (2 * R))

theorem Basic.budget_nn (b : Q.Basic) : 0 ≤ Q.budget :=
  swept_nonneg Q.F (fun _ => ENNReal.toReal_nonneg) Q.a Q.b (by linarith [b.time])

theorem Basic.tilt_nn (b : Q.Basic) (hk : 0 < K) : 0 ≤ Q.tilt K :=
  add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))
    (mul_nonneg hk.le b.budget_nn)

theorem Scaled.phase (S : Q.Scaled q K J A ρ ξ R h β)
    (hc : 0 < C) (ha : 0 < A) (hr : 0 < R) (hh : 0 < h) (hd : δ ≤ 1) :
    Q.phaseBound C A q ≤ (phaseFactor C R * h) * Q.D * β := by
  have nb := S.nn
  have nd : 1 ≤ Q.D := by linarith [S.wide]
  have ub : β ≤ h := S.relative.trans (mul_le_of_le_one_right hh.le hd)
  have us : |Q.slope| ≤ R * h :=
    ((le_mul_of_one_le_left (abs_nonneg _) nd).trans S.slope).trans
      (mul_le_mul_of_nonneg_left ub hr.le)
  have a : Q.tilt A + |Q.slope| ≤ 2 * R * h := by
    linarith only [us,S.phaseTilt,mul_le_mul_of_nonneg_left ub hr.le]
  have d0 : 0 ≤ Q.D := by linarith
  have tn := S.toBasic.tilt_nn ha
  have span := S.span
  have cost := S.cost
  have add : 3 + 2 * Real.pi * (Q.b - Q.a) * (Q.tilt A + |Q.slope|) ≤
      3 * (h * Q.D) + 2 * Real.pi * (R * Q.D) * (2 * R * h) := by
    apply add_le_add (by linarith [S.wideEnough])
    gcongr
  have n := sub_nonneg.mpr S.order
  have cb := S.toBasic.budget_nn
  unfold phaseBound phaseFactor
  apply (add_le_add S.fit (mul_le_mul (mul_le_mul_of_nonneg_left cost hc.le)
    add (by positivity) (by positivity))).trans_eq
  ring

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
