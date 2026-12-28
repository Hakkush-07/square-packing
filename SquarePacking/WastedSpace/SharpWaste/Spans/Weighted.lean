module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Secants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weight the phase by the peak of the long profile

The peak penalty is paid in long variation. Only pairs with one
large and one small angle need the sharp return estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {D p M a x y b : ℝ}

def weight (D M : ℝ) := max (1 - M / D) 0

theorem weight_range (pd : 0 < D) (nm : 0 ≤ M) : weight D M ∈ Icc 0 1 :=
  ⟨le_max_right ..,max_le (sub_le_self _ (div_nonneg nm pd.le)) zero_le_one⟩

theorem weight_loss (pd : 0 < D) (nm : 0 ≤ M) (nx : 0 ≤ x) (cap : x ≤ a) :
    x ≤ a * M / D + weight D M * x := by
  have k := mul_le_mul_of_nonneg_left cap (div_nonneg nm pd.le)
  have l := mul_le_mul_of_nonneg_right (show 1 - M / D ≤ weight D M from le_max_left ..) nx
  rw [mul_div_assoc]
  linarith only [k,l]

theorem weighted_peak (pd : 0 < D) (nm : 0 ≤ M) (le : p ≤ M) (y : ℝ) :
    weight D M * y ≤ D / 4 + max (y - p) 0 := by
  have f : weight D M * M ≤ D / 4 := by
    unfold weight
    rcases le_total (1 - M / D) 0 with b | b
    · rw [max_eq_right b,zero_mul]
      positivity
    rw [max_eq_left b]
    field_simp
    nlinarith [sq_nonneg (D - 2 * M)]
  obtain ⟨lo,hi⟩ := weight_range pd nm
  have a := mul_le_mul_of_nonneg_left (show y ≤ M + max (y - p) 0 from by
    linarith [le_max_left (y - p) (0 : ℝ)]) lo
  rw [mul_add] at a
  exact a.trans (add_le_add f ((mul_le_mul_of_nonneg_right hi
    (le_max_right ..)).trans_eq (one_mul _)))

def jumpPart (a x y : ℝ) := if x < a ∧ 2 * a ≤ y then |y - x| else 0
def jointPart (a x y : ℝ) := if a ≤ x ∧ 2 * a ≤ y then |y - x| else 0

theorem split_product (pd : 0 < D) (nm : 0 ≤ M) (le : p ≤ M) (na : 0 ≤ a)
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (xy : x ≤ y) :
    weight D M * ((x + y) / 2) * |y - x| ≤ (D / 8 + a / 2) * jumpPart a x y +
      2 * a * |y - x| + b * (jointPart a x y + max (y - p) 0) := by
  obtain ⟨lo,hi⟩ := weight_range pd nm
  have nb := hx.1.trans hx.2
  have d := abs_nonneg (y-x)
  have m : 0 ≤ max (y - p) 0 := le_max_right ..
  have k := mul_le_mul_of_nonneg_right hi (show 0 ≤ (x + y) / 2 by
    linarith [hx.1,hy.1])
  rw [one_mul] at k
  by_cases big : 2 * a ≤ y
  · by_cases small : x < a
    · rw [jumpPart,ite_eq_left ⟨small,big⟩,jointPart,ite_eq_right (fun h => small.not_ge h.1)]
      have u : weight D M * ((x + y) / 2) ≤ (D / 8 + a / 2) + max (y - p) 0 := by
        linarith only [weighted_peak pd nm le y,m,small,
          mul_le_mul_of_nonneg_right hi hx.1]
      have h : |y - x| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr xy)]; linarith [hx.1,hy.2]
      linarith only [mul_le_mul_of_nonneg_right u d,mul_le_mul_of_nonneg_right h m,
        mul_nonneg na d]
    have g : a ≤ x := le_of_not_gt small
    rw [jumpPart,ite_eq_right (fun h => small h.1),jointPart,ite_eq_left ⟨g,big⟩]
    have u := k.trans (show (x + y) / 2 ≤ b by linarith [hx.2,hy.2])
    linarith only [mul_le_mul_of_nonneg_right u d,mul_nonneg nb m,mul_nonneg na d]
  rw [jumpPart,ite_eq_right (fun h => big h.2),jointPart,ite_eq_right (fun h => big h.2)]
  have u := k.trans (show (x + y) / 2 ≤ 2 * a by linarith)
  linarith only [mul_le_mul_of_nonneg_right u d,mul_nonneg nb m]

theorem weighted_secant (pd : 0 < D) (nm : 0 ≤ M) (le : p ≤ M) (na : 0 ≤ a)
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hb : b ≤ 1 / 2) :
    weight D M * rise x y ≤ (D / 8 + a / 2) * jumpPart a x y +
      (2 * a + 2 * b^3) * |y - x| + b * (jointPart a x y + max (y - p) 0) := by
  have nb := hx.1.trans hx.2
  rcases le_total x y with xy | yx
  · obtain ⟨lo,hi⟩ := weight_range pd nm
    have u := mul_le_mul_of_nonneg_left (sharp_secant hx hy hb) lo
    have c := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2 * b^3 * |y - x| by positivity)
    linarith only [u,c,split_product pd nm le na hx hy xy]
  rw [rise_zero hy.1 (hx.2.trans hb) yx,mul_zero]
  have m : 0 ≤ max (y - p) 0 := le_max_right ..
  have j : 0 ≤ jumpPart a x y := by unfold jumpPart; split <;> positivity
  have k : 0 ≤ jointPart a x y := by unfold jointPart; split <;> positivity
  positivity

end SquarePacking.WastedSpace.SharpWaste.Spans
