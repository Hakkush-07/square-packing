module

public import SquarePacking.WastedSpace.SharpWaste.SourceBudget
public import SquarePacking.WastedSpace.SharpWaste.NeighborhoodCost
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One horizontal flow on the completed integer board

The cap here is only for constructing the columns. The subsequent
covering tests allow their own choice of cap. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

variable {n k : ℕ} {P : Packing (Fin n) k k}

def cap : ℝ := 1 / 8

theorem cap_pos : 0 < cap := by norm_num [cap]

theorem cap_small : cap ≤ slopeCutoffAngle := by
  unfold cap slopeCutoffAngle
  linarith [Real.pi_gt_three]

theorem cap_range : cap ≤ Real.pi / 8 := by
  unfold cap
  linarith [Real.pi_gt_three]

def velocity (P : Packing (Fin n) k k) :=
  TransportDirection.horizontal.sectionVelocity (capVelocity P.pinwheelCompletion cap)

def times (k : ℕ) := Icc (-5 : ℝ) (k + 5)

theorem duration (k : ℕ) : (-5 : ℝ) ≤ k + 5 := by linarith [Nat.cast_nonneg (α := ℝ) k]

structure Transport (P : Packing (Fin n) k k) where
  F : TransverseFlow (velocity P) (-5)
  cost : ℝ → ℝ
  regular : ContDiff ℝ 1 (velocity P)
  budget : EntryBudget P.pinwheelCompletion cap .horizontal F (k + 5) cost

theorem transport_cost :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k),
      ∃ T : Transport P, (∫ y, T.cost y) ≤ C * P.waste := by
  obtain ⟨C, pc, bound⟩ := label_budget
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨C, pc, ?_⟩
  intro n k P
  have nk := Nat.cast_nonneg (α := ℝ) k
  obtain ⟨cv, _, ef⟩ := flow _ (P.pinwheelCompletion_disjoint nk nk) cap_pos cap_range .horizontal
  obtain ⟨F⟩ := ef (-5)
  obtain ⟨D, d, bd⟩ := bound P nk cap_pos cap_small .horizontal F (by norm_num)
    (show 0 ≤ (k : ℝ) + 5 by positivity)
  exact ⟨⟨F, D, cv, d⟩, bd⟩

namespace Transport

variable (T : Transport P)

def path (y t : ℝ) := T.F.position t y

def angle (y t : ℝ) := signedField P.pinwheelCompletion cap (t, T.path y t)

def source (y t : ℝ) :=
  sourceIntegral T.F t (windowSource P.pinwheelCompletion cap .horizontal) y

theorem continuous_angle (y : ℝ) : Continuous (T.angle y) :=
  (contDiff_signedField _ (P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    cap_pos).continuous.comp (continuous_id'.prodMk (T.F.continuous_trajectory y))

theorem angle_le {y e : ℝ} (sm : e ≤ cap / 2) (dy : T.cost y ≤ e)
    {t : ℝ} (ht : t ∈ times k) : |T.angle y t| ≤ e :=
  (Complex.abs_re_le_norm (capField P.pinwheelCompletion cap (t, T.path y t))).trans
    ((T.budget.low y (dy.trans sm) t ht).1.trans dy)

/-- A reference label with a cheap neighborhood. The two budgets
have different scales, e and H * e. -/
structure Good (y H e : ℝ) : Prop where
  size : 4 ≤ H
  tiny : e ≤ 1 / 32
  small : H * e ≤ 1
  inside : Icc (y - 8 * H) (y + 8 * H) ⊆ Icc 0 (k : ℝ)
  center : T.cost y ≤ e
  mass : neighborhoodCost T.cost (8 * H) y ≤ H * e

namespace Good

variable {T} {y H e : ℝ} (g : T.Good y H e)
include g

theorem nonneg : 0 ≤ e := (T.budget.nonneg _).trans g.center

theorem low : e ≤ cap / 2 := g.tiny.trans (by norm_num [cap])

theorem middle : y ∈ Icc (y - 8 * H) (y + 8 * H) :=
  ⟨by linarith [g.size], by linarith [g.size]⟩

end Good

end Transport

end SquarePacking.Deficiency.StripFlow
