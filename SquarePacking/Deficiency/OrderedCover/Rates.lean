module

public import SquarePacking.Deficiency.OrderedCover.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orders of the projection errors and changes of row

The first moment of the column errors decays as k^(-2/96).
The second moment decays as k^(-80/96), which makes it negligible
even compared with the clipped peak of order k^(-60/96). -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

namespace Parameters

variable (P : Parameters)

theorem tilt_order : Rate (fun k => (P.totals k).tilt) (-60) :=
  (Rate.base (-20)).product (P.s_order.scale 9) (-60) (by decide)

theorem spread_order : Rate (fun k => P.V k + P.Q k) (-40) :=
  P.V_order.add (P.Q_order.relax _ (by decide))

theorem sum_order : Rate (fun k => (P.totals k).sumErr) (-2) := by
  have drift := ((Rate.base (-20)).scale 2).product P.T_order (-2) (by decide)
  exact ((P.spread_order.scale 2).relax (-2) (by decide)).add drift

theorem sq_order : Rate (fun k => (P.totals k).sqErr) (-80) := by
  have drift := ((Rate.base (-20)).sq.scale 8).mul P.Q_order
  have spread := (P.spread_order.sq.scale 8).relax (-80) (by decide)
  exact spread.add (drift.relax (-80) (by decide))

theorem squares_order : Rate (fun k => (P.totals k).squares) (-60) :=
  (P.Q_order.scale 2).add ((P.sq_order.scale 2).relax _ (by decide))

theorem changes_order : Rate (fun k => (P.totals k).changes) (-2) :=
  ((P.W_order.scale 6).relax (-2) (by decide)).add P.sum_order

theorem excess_order : Rate (fun k => (P.totals k).excess (P.κ k)) (-61) := by
  have coeff := P.κ_order.product P.squares_order (-61) (by decide)
  have proj := (((P.tilt_order.scale 2).mul P.sum_order).relax (-61) (by decide)).add
    (P.sq_order.relax (-61) (by decide))
  have trim := ((P.tilt_order.scale 224).mul P.W_order).relax (-61) (by decide)
  exact ((coeff.add proj).add trim).scale 2

theorem price_order :
    Rate (fun k => (P.totals k).price k (P.κ k) (power (-79) k)) (-61) := by
  have root := (Rate.side.mul P.squares_order).root 18 (by decide)
  have change := (P.tilt_order.mul P.changes_order).relax (-61) (by decide)
  exact (P.excess_order.add change).add ((Rate.base (-79)).product root (-61) (by decide))

theorem γ_order : Rate P.γ (-1) :=
  (P.price_order.product (Rate.base 60) (-1) (by decide)).scale (1 / P.p₀)

theorem error_order : Rate P.error (-1) := by
  have heightErr := (P.γ_order.scale 2).add (P.tilt_order.relax (-1) (by decide))
  have changes := heightErr.add ((P.changes_order.scale 2).relax (-1) (by decide))
  have total := P.T_order.add (P.sum_order.relax 18 (by decide))
  have edge := (((P.s_order.scale 12).scale 2).mul total).relax (-1) (by decide)
  exact ((changes.add edge).add (P.sum_order.relax (-1) (by decide))).add (Rate.base (-1))

theorem slope_order : Rate (fun k => (P.totals k).lipschitz) (-60) := by
  have half := P.squares_order.scale (1 / 2)
  have phase := (P.squares_order.add P.Q_order).add
    ((P.tilt_order.mul P.J_order).relax (-60) (by decide))
  simpa only [Totals.lipschitz, totals, div_eq_inv_mul, mul_one] using half.add phase

theorem cost_order :
    Rate (fun k => P.s k + 3 * ((height k : ℝ) + 4) *
      (P.Q k + 2 * (P.totals k).sumErr)) 18 := by
  have a := (height_order.add ((Rate.const 4).relax 20 (by decide))).scale 3
  have b := (P.Q_order.relax (-2) (by decide)).add (P.sum_order.scale 2)
  exact (P.s_order.relax 18 (by decide)).add (a.product b 18 (by decide))

end Parameters

end SquarePacking.Deficiency.OrderedCover
