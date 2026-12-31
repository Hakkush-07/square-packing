module

public import SquarePacking.SquareCovering.Sharp.SelectedPayment
public import SquarePacking.SquareCovering.Sharp.TwoSpans
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated floors and the two prices of a retained grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ W T e N γ ρ η κ μ f : ℝ}
    {d : TransportDirection} {A : AxisProfiles t L δ d}

/-- The long floor uses a fixed fraction of the excess swept by this label cell. -/
def AxisProfiles.Proportional (A : AxisProfiles t L δ d) (W f : ℝ) :=
  ∀ i, (A.Q i).floor = f * swept A.F (density t L 200 ∘ d.physical)
    (edge W i) (edge W (i.val + 1)) A.s A.r

def AxisProfiles.FiniteGrid (A : AxisProfiles t L δ d) (W μ : ℝ) :=
  ∀ i, (A.Q i).low A.F (edge W i) μ ≠ ⊤ ∧ ∀ U, A.upperVar W μ U i ≠ ⊤

namespace AxisProfiles

theorem floor_sum (c : Covers t (rect L L)) (hl : 0 ≤ L) (sr : A.s ≤ A.r)
    (pw : 0 < W) (nf : 0 ≤ f) (fit : OnGrid A.F A.r W A.Q) (floor : A.Proportional W f) :
    (∑ i, W * ((A.Q i).floor / (A.Q i).M)) ≤
      2 * f * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (grid_mass c hl sr pw A.F A.G)
    (mul_nonneg (by norm_num) nf))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc, ← floor i, ← mul_div_assoc, div_le_iff₀ (fit i).1.weight.pos]
  linarith only [mul_le_mul_of_nonneg_right (fit i).2 (fit i).1.nonneg]

theorem low_price (pw : 0 < W) (fin : A.FiniteGrid W μ) :
    (∑ i, W * (A.Q i).price A.F (edge W i) μ) =
      (A.lowCost W μ).toReal / 2 + ∑ i, W * ((A.Q i).floor / (A.Q i).M) := by
  rw [lowCost,ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (fin i).1),Finset.sum_div]
  simp only [WindowProfile.price,mul_add,Finset.sum_add_distrib,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pw.le,mul_div_assoc]

theorem high_price {H : AxisProfiles t L δ .horizontal} (pw : 0 < W)
    (fin : H.FiniteGrid W μ) (a b : ℝ) :
    horizontalCost H.F W μ H.Q a b ≤ (H.highCost W μ).toReal / 2 +
      2 * ∑ i, W * ((H.Q i).floor / (H.Q i).M) := by
  rw [horizontalCost,highCost,ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((fin i).2 univ)),Finset.sum_div,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal pw.le, mul_add, mul_left_comm W 2, mul_div_assoc]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ pw.le
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono ((fin i).2 univ)
    (eVariationOn.mono _ (subset_univ _))) (by norm_num)

end AxisProfiles

end SquarePacking.SquareCovering.Sharp
