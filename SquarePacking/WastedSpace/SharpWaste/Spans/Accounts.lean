module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Return
public import SquarePacking.WastedSpace.SharpWaste.Spans.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two spans use each term at most once

Use closed intervals for the long profile variation and open
strips for the physical measure. No endpoint is charged twice.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {α : Type*} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (W μ : ℝ) (ν : α → Measure ℝ)
    (d : TransportDirection)

def across : TransportDirection → TransportDirection
  | .vertical => .horizontal
  | .horizontal => .vertical

def baseCost := along Q d (low Q R long W μ)
def peakCost := along Q (across d) (high Q R long W μ)
def returnCost := along Q d (moving Q R long ν)

def peakOn (l r : ℝ) :=
  along Q (across d) fun i => if long i then
    variation W (fun t => cut μ ((Q i).clipped (R i) t)) l r else 0

def returnOn (l r : ℝ) := movingMeasure Q R long ν d (zone d (Ioo l r))

theorem peak_split {l x r : ℝ} (lx : l ≤ x) (xr : x ≤ r) :
    peakOn Q R long W μ d l x + peakOn Q R long W μ d x r ≤ peakCost Q R long W μ d := by
  classical
  rw [peakOn,peakOn,peakCost,along,along,along,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : (Q i).d = across d
  · simp only [a,ite_true,high]
    cases e : long i
    · simp
    simp only [ite_true,variation_add W _ lx xr]
    exact mul_le_mul_right (eVariationOn.mono _ (subset_univ _)) _
  simp [a]

theorem return_split (l x r : ℝ) :
    returnOn Q R long ν d l x + returnOn Q R long ν d x r ≤ returnCost Q R long ν d := by
  have dis : Disjoint (zone d (Ioo l x)) (zone d (Ioo x r)) :=
    disjoint_left.mpr fun _ a b => lt_asymm a.2 b.1
  rw [returnOn,returnOn,← measure_union dis (zone_measurable _ measurableSet_Ioo)]
  exact (measure_mono (subset_univ _)).trans_eq (moving_measure Q R long ν d).1

def spanCost (l r : ℝ) := peakOn Q R long W μ d l r + returnOn Q R long ν d l r

theorem span_split {l x r : ℝ} (lx : l ≤ x) (xr : x ≤ r) :
    spanCost Q R long W μ ν d l x + spanCost Q R long W μ ν d x r ≤
      peakCost Q R long W μ d + returnCost Q R long ν d := by
  rw [spanCost,spanCost,add_add_add_comm]
  exact add_le_add (peak_split Q R long W μ d lx xr) (return_split Q R long ν d l x r)

theorem six_eq :
    six Q R long W μ ν =
      baseCost Q R long W μ .vertical + baseCost Q R long W μ .horizontal +
      peakCost Q R long W μ .horizontal + peakCost Q R long W μ .vertical +
      returnCost Q R long ν .vertical + returnCost Q R long ν .horizontal := by
  simp only [six,baseCost,peakCost,returnCost,across,add_assoc]

end SquarePacking.WastedSpace.SharpWaste.Spans
