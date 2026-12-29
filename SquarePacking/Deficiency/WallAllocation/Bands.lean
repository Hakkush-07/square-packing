module

public import SquarePacking.Deficiency.WallPeaks.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Split the three long variation bands once

Low and high costs are additive in the original labels. The middle
cost is additive in time and uses a single cut per axis. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging MovingWindows PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W ν μ y x t : ℝ} {I : Finset ℤ}

def middleProfile (Q : Tube tile δ) (R : Work) (ν μ a : ℝ) :=
  cut ν (min (Q.clipped R a) μ)

def middleVariation (Q : Tube tile δ) (R : Work) (ν μ y t : ℝ) :=
  eVariationOn (middleProfile Q R ν μ) (Icc y t)

def lowCell (Q : Tube tile δ) (R : Work) (ν y t : ℝ) :=
  eVariationOn (fun a => min (Q.clipped R a) ν) (Icc y t)

variable (Q : ↥I → Tube tile δ) (R : ↥I → Work)

def low (W ν y t : ℝ) (S : Set ℝ) :=
  ∫⁻ z in S, cellValue W (fun i _ => lowCell (Q i) (R i) ν y t) z

def middle (W ν μ y t : ℝ) :=
  ∑ i, ENNReal.ofReal W * middleVariation (Q i) (R i) ν μ y t

theorem middle_add (yx : y ≤ x) (xt : x ≤ t) :
    middle Q R W ν μ y x + middle Q R W ν μ x t = middle Q R W ν μ y t := by
  unfold middle
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  simpa only [univ_inter, middleVariation] using eVariationOn.Icc_add_Icc
    (middleProfile (Q i) (R i) ν μ) yx xt (mem_univ _)

theorem long_cost (pos : ∀ i, 0 < (Q i).M) (zero : ∀ i, (Q i).slope = 0)
    (span : ∀ i, Icc y t ⊆ Icc (R i).first (R i).last) (W ν μ : ℝ) :
    low Q R W ν y t univ + middle Q R W ν μ y t + WallPeaks.high Q R W μ y t univ ≤
      longitudinal Q R W ν μ := by
  have lows : low Q R W ν y t univ =
      ∑ i, ENNReal.ofReal W * lowCell (Q i) (R i) ν y t := by
    rw [low, Measure.restrict_univ, cell_integral (fun _ => measurable_const)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [setLIntegral_const, labels, Real.volume_Ioo, cell_width, mul_comm]
  rw [lows,middle,WallPeaks.high_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have nz := (ENNReal.ofReal_pos.mpr (pos i)).ne'
  have eq : (Q i).clipped (R i) = longProfile (Q i) (R i) := by
    have e : (Q i).discrepancy = fun t => |(Q i).mean t| := by
      funext a
      rw [Tube.discrepancy, zero, sub_zero]
    funext a
    rw [Tube.clipped, e]
    rfl
  rw [univ_inter,labels,Real.volume_Ioo,cell_width,← mul_add,← mul_add]
  apply mul_le_mul_right
  apply (ENNReal.mul_le_mul_iff_right nz ENNReal.ofReal_ne_top).mp
  rw [ENNReal.mul_div_cancel nz ENNReal.ofReal_ne_top]
  unfold lowCell middleVariation middleProfile peakVariation bands
  rw [eq, mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_right (eVariationOn.mono _ (span i)) _)
    (mul_le_mul_right (eVariationOn.mono _ (span i)) _))
    (mul_le_mul_right (eVariationOn.mono _ (span i)) _)

theorem split_labels {S : Set ℝ} (ms : MeasurableSet S) :
    low Q R W ν y t S + low Q R W ν y t Sᶜ = low Q R W ν y t univ ∧
    WallPeaks.high Q R W μ y t S + WallPeaks.high Q R W μ y t Sᶜ =
      WallPeaks.high Q R W μ y t univ := by
  unfold low WallPeaks.high
  constructor <;> rw [← lintegral_union ms.compl disjoint_compl_right, union_compl_self]

end SquarePacking.Deficiency.WallAllocation
