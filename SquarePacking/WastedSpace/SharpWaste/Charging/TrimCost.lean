module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing the trim in the coefficient of the gap area

Add the same amount to both midpoint sums so their difference
is unchanged. The two slope bounds control the cost of that
adjustment. Only the change of upper index and the height
sum remain as additive errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Interface

variable {ι : Type*} {η p q ρ : ℝ} (D : Interface ι η p q)

def loss (s : ℝ) := |D.shift| + 2 * |D.drift + s|

def adjusted (x : ℝ) := x + 2 * η * |D.upper - D.lower|

theorem adjusted_slopes (ne : 0 ≤ η) (hp : 4 * η ≤ p) (hq : 4 * η ≤ q)
    (one : p + q = 1) :
    p * |D.upper - D.lower| ≤ 2 * D.adjusted D.left + |D.shift| ∧
    q * |D.upper - D.lower| ≤ 2 * D.adjusted D.right := by
  obtain ⟨le, re⟩ := D.slopes hp hq
  have shift := abs_sub_abs_le_abs_sub (D.upper - D.lower) (D.upper - D.lower + D.shift)
  rw [sub_add_cancel_left, abs_neg] at shift
  have cost := mul_le_mul_of_nonneg_left shift (sub_nonneg.mpr hp)
  have top : (p - 4 * η) * |D.shift| ≤ |D.shift| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  unfold adjusted
  exact ⟨by linarith only [cost, top, le], by linarith only [re]⟩

theorem adjusted_mass (ne : 0 ≤ η) (pr : 0 < ρ) (small : 8 * η ≤ ρ)
    (hp : ρ ≤ p) (hq : ρ ≤ q) (one : p + q = 1) :
    0 ≤ D.area ∧ p * D.adjusted D.left + q * D.adjusted D.right ≤
      (1 + 24 * η / ρ) * D.area + |D.shift| := by
  obtain ⟨nl, nr, mass⟩ := D.mass
  have geom : ρ * (D.left + D.right) ≤ 2 * D.area := by
    linarith only [mass, mul_le_mul_of_nonneg_right hp nl, mul_le_mul_of_nonneg_right hq nr,
      mul_le_mul_of_nonneg_right small (add_nonneg nl nr)]
  have area := le_trans (mul_nonneg pr.le (add_nonneg nl nr)) geom
  refine ⟨by linarith, ?_⟩
  obtain ⟨left, right⟩ := D.adjusted_slopes ne (by linarith) (by linarith) one
  let Z := |D.upper - D.lower|
  have nz : 0 ≤ Z := abs_nonneg _
  have slope : Z ≤ 4 * (D.left + D.right) + 2 * |D.shift| := by
    unfold adjusted at left right
    have sum := congrArg (fun x => x * Z) one
    have tiny := mul_le_mul_of_nonneg_right (show 8 * η ≤ 1 / 2 by linarith) nz
    unfold Z at *
    linarith only [left, right, tiny, sum]
  have trim : 12 * η * (D.left + D.right) ≤ 24 * η / ρ * D.area := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pr]
    linarith only [mul_le_mul_of_nonneg_left geom ne]
  have shift : 4 * η * |D.shift| ≤ |D.shift| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have cost := mul_le_mul_of_nonneg_left slope ne
  have same := congrArg (fun x => x * (η * Z)) one
  unfold adjusted
  unfold Z at cost same
  linarith only [mass, trim, shift, cost, same]

theorem contact (ne : 0 ≤ η) (pr : 0 < ρ) (small : 8 * η ≤ ρ)
    (hp : ρ ≤ p) (hq : ρ ≤ q) (one : p + q = 1) (s : ℝ) :
    ContactEstimate p q (D.sign * (D.lower - s)) (D.sign * (D.upper - s))
      (D.adjusted D.left) (D.adjusted D.right)
      ((1 + 24 * η / ρ) * D.area) (D.loss s) := by
  obtain ⟨a, b⟩ := D.adjusted_slopes ne (by linarith) (by linarith) one
  have hs : |D.shift| ≤ D.loss s := le_add_of_nonneg_right (by positivity)
  refine ⟨(D.adjusted_mass ne pr small hp hq one).2.trans (by linarith), ?_, ?_, ?_⟩
  · have le : |q * D.shift| ≤ |D.shift| := by
      rw [abs_mul, abs_of_nonneg (pr.le.trans hq)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have eq : 2 * (D.adjusted D.left - D.adjusted D.right) -
        (D.sign * (D.lower - s) + D.sign * (D.upper - s)) =
        D.sign * (q * D.shift + 2 * (D.drift + s)) := by
      unfold adjusted
      linarith only [D.balance one]
    rw [eq, abs_mul, D.unit, one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add le le_rfl
  · rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, D.unit, one_mul]
    exact a.trans (by linarith)
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, D.unit, one_mul]
  exact b.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hs))

end Interface

end SquarePacking.WastedSpace.SharpWaste.Charging
