module

public import SquarePacking.Deficiency.StripFlow.Basic
public import SquarePacking.WastedSpace.SharpWaste.Spans.RemotePhase
import SquarePacking.WastedSpace.SharpWaste.Spans.Stationary
import SquarePacking.WastedSpace.UniformWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two ends of a cheap trajectory

Control the exit height by comparing with the two stationary exterior
walls. The initial bound on the source then identifies its integer
before any estimate for the total travel is needed. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open Spans

namespace Transport.Good

variable {n k : ℕ} {P : Packing (Fin n) k k} {T : Transport P} {e H y : ℝ}
  (g : T.Good y H e)

include g

theorem on_board {t : ℝ} (ht : t ∈ times k) : T.path y t ∈ Icc 0 (k : ℝ) := by
  have h : 0 < 8 * H := by linarith [g.size]
  have sub := T.budget.covers T.regular ht h (a := T.path y t) (R := 1) (by
    change |T.path y t - T.path y t| + 1 + neighborhoodCost T.cost (8 * H) y ≤ _
    rw [sub_self, abs_zero]
    linarith [g.mass, g.small, g.size])
  have nk := Nat.cast_nonneg (α := ℝ) k
  have inc : T.F.position t '' Icc (y - 8 * H) (y + 8 * H) ⊆ Icc (-1) (k + 1 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    have m := g.inside hx
    have l := (T.F.strictMono_position t).monotone (show -1 ≤ x by linarith [m.1])
    have r := (T.F.strictMono_position t).monotone (show x ≤ (k : ℝ) + 1 by linarith [m.2])
    rw [fixed_wall nk cap_pos cap_range (d := .horizontal) (P := P) T.F (.inl le_rfl)] at l
    rw [fixed_wall nk cap_pos cap_range (d := .horizontal) (P := P) T.F (.inr le_rfl)] at r
    exact ⟨l, r⟩
  have both := sub.trans inc
  have le := (both (left_mem_Icc.mpr (by linarith))).1
  have ge := (both (right_mem_Icc.mpr (by linarith))).2
  exact ⟨by linarith, by linarith⟩

theorem exit_phase : ‖gridPhase (T.source y (k + 5)) - 1‖ ≤ e := by
  have ht : (k : ℝ) + 5 ∈ times k := right_mem_Icc.mpr (duration k)
  have res := (T.budget.low y (g.center.trans g.low) _ ht).2.2.2
  have nk := Nat.cast_nonneg (α := ℝ) k
  have one : gridPhase k = 1 := by simpa using gridPhase_intCast (k : ℤ)
  unfold pathResidual at res
  rw [left_phase P nk .horizontal (g.inside g.middle),
    right_phase P nk .horizontal (z := T.F.position _ y) (g.on_board ht), one, one_mul] at res
  exact res.trans g.center

theorem source_small (short : 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1) :
    |T.source y (k + 5)| ≤ e := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi : (k : ℝ) + 5 ∈ times k := right_mem_Icc.mpr (duration k)
  have lo : (-5 : ℝ) ∈ times k := left_mem_Icc.mpr (duration k)
  have dev := source_time T.F (window_source_regular hd cap_pos cap_small .horizontal).1.continuous
    (y := y) hi lo (A := 4 * e ^ 2) (by
      intro x hx
      have h := T.angle_le g.low g.center hx
      have cmp := secant_difference h (show |(0 : ℝ)| ≤ e by simpa using g.nonneg)
        ((g.low.trans (half_le_self cap_pos.le)).trans cap_small)
      rw [Real.cos_zero, inv_one, sub_zero] at cmp
      exact cmp.trans ((mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) g.nonneg)).trans_eq
        (by ring)))
  have zero : sourceIntegral T.F (-5) (windowSource P.pinwheelCompletion cap .horizontal) y = 0 :=
    intervalIntegral.integral_same
  rw [zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr (duration k))] at dev
  let q := T.source y (k + 5)
  have first : |q| ≤ 1 / 4 := dev.trans (by linarith only [short])
  have r : round q = 0 := round_eq_zero_iff.mpr
    ⟨by linarith [(abs_le.mp first).1], by linarith [(abs_le.mp first).2]⟩
  have final := (boundaryPhaseDefect_bounds q).1.trans g.exit_phase
  rw [integerDistance, r, Int.cast_zero, sub_zero] at final
  change |q| ≤ e
  linarith [abs_nonneg q]

end Transport.Good

end SquarePacking.Deficiency.StripFlow
