module

public import SquarePacking.WastedSpace.SharpWaste.PhaseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two complementary overlaps at a staggered interface

The left and right overlaps have nominal lengths p and q. Their
midpoint heights are already summed with the transverse weights.
All errors in the four input inequalities are absolute errors,
in the same units as the area F of the trimmed gaps.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

/-- Finite contact inequalities. The signed endpoint sums u and v
have the common reference slope subtracted. -/
structure ContactEstimate (p q u v L R F ε : ℝ) : Prop where
  area : p * L + q * R ≤ F + ε
  balance : |2 * (L - R) - (u + v)| ≤ ε
  left : p * |v - u| ≤ 2 * L + ε
  right : q * |v - u| ≤ 2 * R + ε

variable {p q u v L R F ε ρ : ℝ}

private theorem envelope (h : ContactEstimate p q u v L R F ε)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p + q = 1) :
    max (p * |v - u| - q * (u + v)) (q * |v - u| + p * (u + v)) ≤
      2 * F + 4 * ε := by
  have he := (abs_nonneg _).trans h.balance
  obtain ⟨lo, hi⟩ := abs_le.mp h.balance
  have l := mul_le_mul_of_nonneg_left lo hp
  have r := mul_le_mul_of_nonneg_left hi hq
  have pe := mul_le_of_le_one_left he (show p ≤ 1 by linarith)
  have qe := mul_le_of_le_one_left he (show q ≤ 1 by linarith)
  apply max_le
  · linarith only [h.area, h.left, r, qe, congrArg (fun x => x * L) one]
  · linarith only [h.area, h.right, l, pe, congrArg (fun x => x * R) one]

private theorem control (hp : ρ ≤ p) (hq : ρ ≤ q) (hr : 0 ≤ ρ)
    (one : p + q = 1) (hu : 0 ≤ u + v) :
    max (|abs v - abs u|) (ρ * (|u| + |v|)) ≤ q * |v - u| + p * (u + v) := by
  have a := abs_abs_sub_abs_le_abs_sub v u
  have b := abs_abs_sub_abs_le_abs_sub v (-u)
  rw [abs_neg, sub_neg_eq_add, add_comm v, abs_of_nonneg hu] at b
  have t : |u| + |v| ≤ |v - u| + (u + v) := by
    rcases le_total 0 u with hu' | hu' <;> rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu', abs_of_nonneg hv]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [abs_of_nonneg hu', abs_of_nonpos hv]
      linarith [neg_le_abs (v - u)]
    · rw [abs_of_nonpos hu', abs_of_nonneg hv]
      linarith [le_abs_self (v - u)]
    · rw [abs_of_nonpos hu', abs_of_nonpos hv]
      linarith [abs_nonneg (v - u)]
  apply max_le
  · have np := hr.trans hp
    have nq := hr.trans hq
    linarith only [mul_le_mul_of_nonneg_left a nq, mul_le_mul_of_nonneg_left b np,
      congrArg (fun x => x * |abs v - abs u|) one]
  · exact (mul_le_mul_of_nonneg_left t hr).trans (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hp hu))

/-- The first term pays for a change of absolute slope. The second
pays even when the two signed slopes nearly cancel. -/
theorem contact_bound (h : ContactEstimate p q u v L R F ε)
    (hp : ρ ≤ p) (hq : ρ ≤ q) (hr : 0 ≤ ρ) (one : p + q = 1) :
    max (|abs v - abs u|) (ρ * (|u| + |v|)) ≤ 2 * F + 4 * ε := by
  apply le_trans _ (envelope h (hr.trans hp) (hr.trans hq) one)
  rcases le_total 0 (u + v) with hs | hs
  · exact (control hp hq hr one hs).trans (le_max_right ..)
  have c := control hq hp hr ((add_comm ..).trans one)
    (by linarith : 0 ≤ -u + -v)
  rw [abs_neg, abs_neg, neg_sub_neg, abs_sub_comm u v] at c
  exact c.trans ((by linarith : p * |v - u| + q * (-u + -v) ≤ p * |v - u| - q * (u + v)).trans
    (le_max_left ..))

end SquarePacking.WastedSpace.SharpWaste.Charging
