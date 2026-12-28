module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two tests using a single high inclination

For a jump from a small to a large angle use the actual high
inclination P in the peak weight. A second test has weight one.
Both pay for the same smoothing and long profile errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans

theorem peak_error {P M p y θ h : ℝ} (pp : 0 < P) (nm : 0 ≤ M) (le : p ≤ M)
    (raw : θ ≤ h ∨ θ = P) (big : 2 * h ≤ y) :
    weight P M * y ≤ 2 * |y - θ| + max (y - p) 0 := by
  obtain ⟨lo, hi⟩ := weight_range pp nm
  have nh : 0 ≤ max (y - p) 0 := le_max_right ..
  have δ := mul_le_mul_of_nonneg_right hi (abs_nonneg (y - θ))
  have d := mul_le_mul_of_nonneg_left (le_abs_self (y - θ)) lo
  have e : weight P M * y ≤ weight P M * θ + |y - θ| := by linarith only [d, δ]
  rcases raw with low | rfl
  · rcases le_total θ 0 with z | z
    · linarith [mul_nonpos_of_nonneg_of_nonpos lo z, abs_nonneg (y - θ)]
    · linarith [mul_le_mul_of_nonneg_right hi z, le_abs_self (y - θ)]
  have bound : weight θ M * θ ≤ |y - θ| + max (y - p) 0 := by
    unfold weight
    rw [max_mul_of_nonneg _ _ pp.le, zero_mul, sub_mul, div_mul_cancel₀ _ pp.ne']
    exact max_le (by linarith [le_max_left (y - p) (0 : ℝ), neg_le_abs (y - θ)])
      (add_nonneg (abs_nonneg _) nh)
  linarith only [bound, e]

theorem split_bound {x y w h c b v : ℝ}
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hb : b ≤ 1 / 2)
    (hw : w ∈ Icc 0 1) (hh : 0 ≤ h) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (test : 2 * h ≤ y → w * y ≤ c + v) :
    w * rise x y ≤ (c / 2 + h / 2) * jumpPart h x y +
      (2 * h + 2 * b ^ 3) * |y - x| + b * (jointPart h x y + v) := by
  have nb := hx.1.trans hx.2
  have j : 0 ≤ jumpPart h x y := by unfold jumpPart; split <;> positivity
  have k : 0 ≤ jointPart h x y := by unfold jointPart; split <;> positivity
  rcases le_total y x with yx | xy
  · rw [rise_zero hy.1 (hx.2.trans hb) yx, mul_zero]; positivity
  have d := abs_nonneg (y - x)
  have m : |y - x| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr xy)]; linarith [hy.2, hx.1]
  have z := mul_le_mul_of_nonneg_left (sharp_secant hx hy hb) hw.1
  have r := mul_le_mul_of_nonneg_right hw.2 (by positivity : 0 ≤ 2 * b^3 * |y - x|)
  have u := mul_le_mul_of_nonneg_right hw.2 hx.1
  have v' := mul_le_mul_of_nonneg_right hw.2 hy.1
  by_cases high : 2 * h ≤ y
  · by_cases low : x < h
    · rw [jumpPart, ite_eq_left ⟨low, high⟩, jointPart, ite_eq_right (fun a => low.not_ge a.1)]
      have e : w * ((x + y) / 2) ≤ c / 2 + h / 2 + v := by linarith only [u, low, hv, test high]
      linarith only [z, r, mul_le_mul_of_nonneg_right e d, mul_le_mul_of_nonneg_left m hv,
        mul_nonneg hh d]
    · rw [jointPart, ite_eq_left ⟨le_of_not_gt low, high⟩]
      have e : w * ((x + y) / 2) ≤ b := by linarith only [hx.2, hy.2, u, v']
      have f : 0 ≤ (c / 2 + h / 2) * jumpPart h x y := by positivity
      linarith only [z, r, mul_le_mul_of_nonneg_right e d, f, mul_nonneg nb hv, mul_nonneg hh d]
  · rw [jumpPart, ite_eq_right (fun a => high a.2), jointPart, ite_eq_right (fun a => high a.2)]
    have e : w * ((x + y) / 2) ≤ 2 * h := by linarith only [u, v', high, xy]
    linarith only [z, r, mul_le_mul_of_nonneg_right e d, mul_nonneg nb hv]

theorem two_tests {x y h P M p b θ : ℝ}
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hb : b ≤ 1 / 2)
    (hh : 0 ≤ h) (pp : 0 < P) (nm : 0 ≤ M) (le : p ≤ M)
    (raw : θ ≤ h ∨ θ = P) (upper : θ ≤ P) :
    let err := (2 * h + 2 * b ^ 3) * |y - x| + b * (jointPart h x y + (2 * |y - θ| + max (y - p) 0))
    weight P M * rise x y ≤ h / 2 * jumpPart h x y + err ∧
    rise x y ≤ (P / 2 + h / 2) * jumpPart h x y + err := by
  intro err
  have nv : 0 ≤ 2 * |y - θ| + max (y - p) 0 := add_nonneg (by positivity) (le_max_right ..)
  constructor
  · have a := split_bound hx hy hb (weight_range pp nm) hh (le_refl 0) nv
      (fun big => by rw [zero_add]; exact peak_error pp nm le raw big)
    simpa only [zero_div, zero_add, add_assoc, err] using a
  · have a := split_bound hx hy hb (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      hh pp.le nv (fun _ => by
        linarith [le_abs_self (y - θ), abs_nonneg (y - θ),
          le_max_right (y - p) (0 : ℝ)])
    simpa only [one_mul, add_assoc, err] using a

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
