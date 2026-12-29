module

public import SquarePacking.Deficiency.WallAllocation.Caps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral of the middle cap

The time cut occurs once per side. Its contribution and the floor
are kept separate from the leading middle variation. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W ν μ y t d : ℝ} {I : Finset ℤ}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work)

def caps (W ν μ d y t : ℝ) :=
  cellValue W (fun i _ => cap (Q i) (R i) ν μ d y t)

def sectionCost (W ν μ t : ℝ) :=
  ∑ i, ENNReal.ofReal W * ENNReal.ofReal (middleProfile (Q i) (R i) ν μ t)

theorem cap_data (basic : ∀ i, (Q i).Basic) (pw : 0 < W) (pd : 0 < d) (ν μ y t : ℝ) :
    Measurable (caps Q R W ν μ d y t) ∧ Integrable (caps Q R W ν μ d y t) ∧
      ∀ x, 0 ≤ caps Q R W ν μ d y t x := by
  have m : Measurable (caps Q R W ν μ d y t) := cell_measurable (fun _ => measurable_const)
  have nn (i) : 0 ≤ cap (Q i) (R i) ν μ d y t := cap_nonneg (basic i) pd
  have all (x) := cell_nonneg (W := W) (v := fun i _ => cap (Q i) (R i) ν μ d y t)
    (fun i _ => nn i) x
  refine ⟨m, ⟨m.aestronglyMeasurable, ?_⟩, all⟩
  unfold HasFiniteIntegral caps
  simp_rw [Real.eNorm_eq_ofReal (all _)]
  rw [cell_constant pw nn]
  exact ENNReal.ofReal_lt_top

private theorem per_cell {Q : Tube tile δ} {R : Work} (basic : Q.Basic)
    (pd : 0 < d) (ν μ y t : ℝ) :
    ENNReal.ofReal (2 * d) * ENNReal.ofReal (cap Q R ν μ d y t) ≤
      middleVariation Q R ν μ y t + ENNReal.ofReal (middleProfile Q R ν μ y) +
        ENNReal.ofReal (middleProfile Q R ν μ t) + 2 * ENNReal.ofReal (Q.floor / Q.M) := by
  have left := middle_nonneg Q R ν μ y
  have right := middle_nonneg Q R ν μ t
  have nf := div_nonneg basic.floor basic.weight.pos.le
  have eq : 2 * d * cap Q R ν μ d y t =
      (middleVariation Q R ν μ y t).toReal + middleProfile Q R ν μ y +
        middleProfile Q R ν μ t + 2 * (Q.floor / Q.M) := by
    rw [cap, mul_assoc, mul_div_cancel₀ _ pd.ne']
    ring
  rw [← ENNReal.ofReal_mul (by positivity), eq, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) right,
    ENNReal.ofReal_add ENNReal.toReal_nonneg left,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact add_le_add (add_le_add (add_le_add ENNReal.ofReal_toReal_le le_rfl) le_rfl) le_rfl

theorem cap_integral (basic : ∀ i, (Q i).Basic) (pw : 0 < W) (pd : 0 < d) (ν μ y t : ℝ) :
    ENNReal.ofReal (2 * d) * (∫⁻ x, ENNReal.ofReal (caps Q R W ν μ d y t x)) ≤
      middle Q R W ν μ y t + sectionCost Q R W ν μ y + sectionCost Q R W ν μ t +
        2 * ∫⁻ x, ENNReal.ofReal (cellValue W (fun i _ => (Q i).floor / (Q i).M) x) := by
  have capNN (i) : 0 ≤ cap (Q i) (R i) ν μ d y t := cap_nonneg (basic i) pd
  have floorNN (i) := div_nonneg (basic i).floor (basic i).weight.pos.le
  rw [caps, cell_constant pw capNN, cell_constant pw floorNN,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg pw.le (capNN i)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg pw.le (floorNN i)),
    middle, sectionCost, sectionCost, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul pw.le, ENNReal.ofReal_mul pw.le, mul_left_comm]
  apply (mul_le_mul_right (per_cell (basic i) pd ν μ y t) _).trans_eq
  ring

theorem section_zero {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : ↥I → Tube P.pinwheelCompletion δ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (basic : ∀ i, (Q i).Basic) (zero : ∀ i, (Q i).slope = 0) (nv : 0 ≤ ν)
    (out : t ≤ -2 ∨ L + 2 ≤ t) (W μ : ℝ) :
    sectionCost Q R W ν μ t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [exterior hl hp hs (basic i) (zero i) nv out, ENNReal.ofReal_zero, mul_zero]

end SquarePacking.Deficiency.WallAllocation
