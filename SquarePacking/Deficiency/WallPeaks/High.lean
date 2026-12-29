module

public import SquarePacking.Deficiency.WallPeaks.Partner
public import SquarePacking.Deficiency.PhysicalWindows.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High variation charged to the original labels

Only labels in the enlarged height interval are charged. The
longitudinal account in W13 includes the same high variation. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPeaks

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {n : ℕ} {L l r δ W U Y e α β K J A ρ ξ D b γ η : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    {cost : ℝ → ℝ} {y t h p u μ : ℝ} {S B : Set ℝ}

open MovingWindows

def high {ι : Type} {tile : ι → UnitSquare}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work) (W μ y t : ℝ) (B : Set ℝ) :=
  ∫⁻ a in B, cellValue W (fun i _ => peakVariation (Q i) (R i) μ y t) a

theorem high_sum {ι : Type} {tile : ι → UnitSquare}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work) (W μ y t : ℝ)
    (B : Set ℝ) :
    high Q R W μ y t B = ∑ i : ↥I, volume (B ∩ labels W i) *
      peakVariation (Q i) (R i) μ y t := by
  unfold high cellValue
  have m (i : ↥I) : MeasurableSet (labels W i) := measurableSet_Ioo
  dsimp only
  rw [lintegral_finsetSum _ (fun i _ =>
    (measurable_const (a := peakVariation (Q i) (R i) μ y t)).indicator (m i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator (m i), Measure.restrict_restrict (m i),
    inter_comm, setLIntegral_const,mul_comm]

theorem charge_high (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (span : ∀ i, Icc y t ⊆ Icc (R i).first (R i).last) (ν μ : ℝ) :
    (∑ i, ENNReal.ofReal W * peakVariation (Q i) (R i) μ y t) ≤
      longitudinal Q R W ν μ := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_right
  have pos := (grid.tube i).scaled.weight.pos
  have eq : (Q i).clipped (R i) = longProfile (Q i) (R i) := by
    have e : (Q i).discrepancy = fun t => |(Q i).mean t| := by
      funext x
      rw [Tube.discrepancy,(grid.tube i).slope,sub_zero]
    funext x
    rw [Tube.clipped,e]
    rfl
  unfold peakVariation
  rw [eq]
  apply (eVariationOn.mono _ (span i)).trans
  have nz : ENNReal.ofReal (Q i).M ≠ 0 := by positivity
  apply (ENNReal.mul_le_mul_iff_right nz ENNReal.ofReal_ne_top).mp
  rw [ENNReal.mul_div_cancel nz ENNReal.ofReal_ne_top]
  exact le_add_self

theorem floor_bound (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ) :
    (∫⁻ a, ENNReal.ofReal (cellValue W (fun i _ => (Q i).floor / (Q i).M) a)) ≤
      ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste)) := by
  have basic (i) := (grid.tube i).scaled.toBasic
  have nn (i) := div_nonneg (basic i).floor (basic i).weight.pos.le
  rw [cell_constant pw nn]
  apply ENNReal.ofReal_le_ofReal
  have total := sum_budgets (T := Q) (S := Finset.univ) hl grid.parallel
    (fun i _ => (grid.tube i).axis) (fun i _ => basic i)
  apply le_trans _ (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2 * ξ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have mass := (grid.tube i).mass
  rw [cell_width] at mass
  have enough : W ≤ 2 * (Q i).M := by nlinarith
  rw [(grid.tube i).scaled.floorSize,← mul_div_assoc,div_le_iff₀ (basic i).weight.pos]
  linarith only [mul_le_mul_of_nonneg_right enough (mul_nonneg nf (basic i).budget_nn)]

end SquarePacking.Deficiency.WallPeaks
