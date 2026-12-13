module

public import SquarePacking.Piercing.SideThree.FractionalLower
public import SquarePacking.Piercing.SideThree.Twenty
public import SquarePacking.CubePacking.SideThree.Classification
public import SquarePacking.CubePacking.TwentyTwo.Cover

/-! # Integral and fractional witnesses at side three

Includes the computer-assisted twenty-mark result, the independent 21-point
construction and fractional bounds from moving tiles and the 42-mark cover.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open CubePacking MeasureTheory
open scoped ENNReal

theorem closedNumber_three_le_twenty_one : closedNumber 3 3 ≤ 21 := by
  rw [← TwentyTwo.card_marks]
  exact closedNumber_le_of_cover TwentyTwo.point TwentyTwo.twenty_one_point_lemma

open Seventeen in
/-- Give each light mark mass 1/3 and each edge midpoint mass 2/3. -/
theorem fractionalNumber_three_le_eighteen (orientation : Orientation.Cover) :
    fractionalNumber 3 3 ≤ 18 := by
  classical
  let μ := markMeasure lightPoint + (2 : ℝ≥0∞) • markMeasure edgePoint
  have total : μ Set.univ = 54 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, markMeasure_univ]
    exact_mod_cast total_weight
  have cover (q : UnitCube) (hq : q.closedTile ⊆ container 3) :
      (3 : ℝ≥0∞) ≤ μ q.closedTile := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, markMeasure_apply]
    exact_mod_cast @three_le_weight orientation q hq
  apply (fractionalNumber_le_of_mass μ (m := 3) (by decide) (by rw [total]; simp) cover).trans
  rw [total]
  apply ENNReal.div_le_of_le_mul
  norm_num

/-- The two endpoints use independent geometric inputs. -/
theorem fractionalNumber_three_interval (geometry : SideThree.OrbitGeometry .twoPrisms)
    (orientation : Seventeen.Orientation.Cover) :
    (52 / 3 : ℝ≥0∞) ≤ fractionalNumber 3 3 ∧ fractionalNumber 3 3 ≤ 18 :=
  ⟨SideThree.lower_two_prisms geometry, fractionalNumber_three_le_eighteen orientation⟩

end SquarePacking.Piercing
