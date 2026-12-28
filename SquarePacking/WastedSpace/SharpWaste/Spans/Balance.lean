module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching the two variation coefficients on finite boards

Use a small additive slack in the cap before selecting the column.
This gives a uniform admissible error even when the low variation
is zero. No convergence of the individual six accounts is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Real FourAngles

def distance (a : ℝ) := 2 * √2 * √a

def price (a : ℝ) := distance a / 16

def tolerance (s : ℝ) := s * price s * s

variable {a s B T N r : ℝ}

theorem distance_pos (p : 0 < a) : 0 < distance a := by unfold distance; positivity

theorem price_pos (p : 0 < a) : 0 < price a := div_pos (distance_pos p) (by norm_num)

theorem tolerance_pos (p : 0 < s) : 0 < tolerance s :=
  mul_pos (mul_pos p (price_pos p)) p

theorem balance (p : 0 < a) :
    a / (2 * distance a) = price a ∧ distance a ^ 2 = 8 * a := by
  have d : distance a ^ 2 = 8 * a := by
    unfold distance
    rw [mul_pow,mul_pow,sq_sqrt p.le,sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have dp := distance_pos p
  exact ⟨(div_eq_iff (by positivity)).mpr (by unfold price; linarith),d⟩

theorem cost_weight (r : ℝ) (p : 0 < a) :
    a * price a * (directionalCost r a - 2 * a) = 4 * (1 - r) := by
  have h := sq_sqrt p.le
  unfold directionalCost price distance
  rw [add_sub_cancel_left]
  field_simp
  rw [h,sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem direction (hr : r < 1) (ns : 0 < s) (nb : 0 ≤ B)
    (cap : a = B / 2 + s)
    (test : 4 * (1 - r) ≤ a * price a * (T + N) + tolerance s) :
    coefficientAt r ≤ B + T + N + 3 * s := by
  have sa : s ≤ a := by linarith
  have pa := ns.trans_le sa
  have le : price s ≤ price a := by
    unfold price distance
    gcongr
  have loss : tolerance s ≤ a * price a * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul sa le (price_pos ns).le pa.le) ns.le
  have pay : directionalCost r a - 2 * a ≤ T + N + s := by
    apply le_of_mul_le_mul_left _ (mul_pos pa (price_pos pa))
    rw [cost_weight r pa,mul_add]
    exact test.trans (add_le_add le_rfl loss)
  linarith only [pay,cap,(minimum hr pa).1]

/-- T is the high variation in the opposite direction to B and N. -/
def Test (r s B T N : ℝ) :=
  let a := B / 2 + s
  4 * (1 - r) ≤ a * price a * (T + N) + tolerance s

theorem both_directions {Bv Bh Tv Th Nv Nh w : ℝ}
    (hr : r < 1) (hs : 0 < s) (v : 0 ≤ Bv) (h : 0 ≤ Bh)
    (col : Test r s Bv Th Nv) (row : Test r s Bh Tv Nh)
    (total : Bv + Bh + Tv + Th + Nv + Nh ≤ 2 * w + s) :
    coefficientAt r ≤ w + 7 / 2 * s := by
  have cv := direction (T := Th) (N := Nv) hr hs v rfl col
  have ch := direction (T := Tv) (N := Nh) hr hs h rfl row
  linarith only [cv,ch,total]

end SquarePacking.WastedSpace.SharpWaste.Spans
