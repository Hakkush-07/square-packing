module

public import SquarePacking.Deficiency.WallPrice.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measurability after height-dependent deletion

Process the sampled columns from left to right. Each zero test
is measurable, and a deleted column leaves the last value unchanged. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Sampling

variable {X : Type*} {Z : Type*} [MeasurableSpace Z]

private theorem steps (xs : List X) {u : Z → X → ℝ}
    (hu : ∀ x ∈ xs, Measurable (fun z => u z x)) {v : Z → ℝ} (hv : Measurable v) :
    Measurable (fun z => OpenList.steps Real.sqrt (v z)
      (((xs.map (u z)).filter fun a => a != 0) ++ [0])) := by
  classical
  induction xs generalizing v with
  | nil =>
    simp only [List.map_nil,List.filter_nil,List.nil_append,OpenList.steps,add_zero]
    exact Real.continuous_sqrt.measurable.comp
      (continuous_abs.measurable.comp (measurable_const.sub hv))
  | cons x xs ih =>
    have hx := hu x List.mem_cons_self
    have tail := fun a (ha : a ∈ xs) => hu a (List.mem_cons_of_mem x ha)
    have add : Measurable (fun z => Real.sqrt |u z x - v z|) :=
      Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (hx.sub hv))
    have zero : MeasurableSet {z | u z x = 0} := measurableSet_eq_fun hx measurable_const
    have both := @Measurable.piecewise Z ℝ _ _ _ _ _ (Classical.decPred _)
      zero (ih tail hv) (add.add (ih tail hx))
    convert both using 1
    funext z
    by_cases eq : u z x = 0
    · simp [eq,Set.piecewise]
    simp [eq,OpenList.steps,Set.piecewise]

theorem measurable_jumps [LinearOrder X] {m : ℕ} {l r : ℕ → Option X} {u : Z → X → ℝ}
    (hu : ∀ x ∈ columns m l ++ columns m r, Measurable (fun z => u z x)) :
    Measurable (fun z => jumps m l r (u z)) := by
  have h := steps _ hu (measurable_const (a := (0:ℝ)))
  simp only [List.map_append,List.filter_append] at h
  exact h

end SquarePacking.Deficiency.WallPrice
