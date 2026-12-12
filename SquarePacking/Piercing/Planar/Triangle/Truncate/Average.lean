module

public import SquarePacking.Piercing.Planar.Triangle.Truncate.Pointwise
public import SquarePacking.Piercing.Planar.Triangle.Face
import SquarePacking.Piercing.Planar.Triangle.Eliminate.Cubic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averaging the correction along a single edge

For t > 1 write z = √(t²−1). The horizontal excess is supported on angles
up to arctan z and integrates against q−t sin θ to give
q(z−arctan z)−(t−1)²/2. The arctangent remainder estimate shows this is
nonnegative for q ≥ z/2. A reflection gives the vertical integral.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.Truncate

open Real Set intervalIntegral MeasureTheory

variable {t q z : ℝ}

private theorem remainder (ht : 1 ≤ t) (ht' : t ≤ √2)
    (hz : 0 ≤ z) (he : z ^ 2 = t ^ 2 - 1) (hq : z / 2 ≤ q) :
    0 ≤ q * (z - arctan z) - (t - 1) ^ 2 / 2 := by
  have hs := pow_le_pow_left₀ (zero_le_one.trans ht) ht' 2
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have h₁ : 15 + 9 * z ^ 2 ≤ 5 * (t + 1) ^ 2 := by linarith only [he, hs, ht]
  have h₂ : (t - 1) ^ 2 * (t + 1) ^ 2 = z ^ 4 := by
    rw [← mul_pow, show (t - 1) * (t + 1) = z ^ 2 by linarith only [he]]
    ring
  have h₃ : (t - 1) ^ 2 ≤ z * (5 * z ^ 3 / (15 + 9 * z ^ 2)) := by
    field_simp
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (t - 1))]
  have h₄ := mul_le_mul hq (arctan_remainder_bound hz) (by positivity)
    ((by positivity : 0 ≤ z / 2).trans hq)
  linarith only [h₃, h₄]

private def horizontal (t q θ : ℝ) := credit q (t * cos θ) (t * sin θ)

private theorem integrable (t q a b : ℝ) :
    IntervalIntegrable (horizontal t q) volume a b :=
  Continuous.intervalIntegrable (by unfold horizontal credit excess; fun_prop) _ _

private theorem active {a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ π / 2)
    (he : t * cos a = 1) :
    (∫ θ in (0 : ℝ)..π / 2, horizontal t q θ) = q * (t * sin a - a) - (t - 1) ^ 2 / 2 := by
  have off : (∫ θ in a..π / 2, horizontal t q θ) = 0 := by
    refine (integral_congr (g := fun _ => (0 : ℝ)) ?_).trans integral_zero
    rw [uIcc_of_le ha']
    intro θ hθ
    have le : t * cos θ ≤ 1 := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ha
        (hθ.2.trans (by linarith [pi_pos])) hθ.1) ht
    change horizontal t q θ = 0
    rw [horizontal, credit, excess, max_eq_right (sub_nonpos.mpr le), zero_mul]
  let F (θ : ℝ) := q * (t * sin θ - θ) + (t * cos θ - 1) ^ 2 / 2
  have on_part : (∫ θ in (0 : ℝ)..a, horizontal t q θ) = F a - F 0 := by
    apply integral_eq_sub_of_hasDerivAt _ (integrable ..)
    intro θ hθ
    rw [uIcc_of_le ha] at hθ
    have le : 1 ≤ t * cos θ := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hθ.1
        (ha'.trans (by linarith [pi_pos])) hθ.2) ht
    have s := (hasDerivAt_sin θ).const_mul t
    have c := (hasDerivAt_cos θ).const_mul t
    convert ((s.sub (hasDerivAt_id' θ)).const_mul q).add
      (((c.sub_const 1).pow 2).div_const 2) using 1
    norm_num [horizontal, credit, excess, max_eq_left (sub_nonneg.mpr le)]
    ring
  rw [← integral_add_adjacent_intervals (integrable t q 0 a) (integrable t q a _), off, on_part]
  simp only [F, he, sin_zero, cos_zero]
  ring

private theorem horizontal_nonneg (ht : 0 ≤ t) (ht' : t ≤ √2) (hq : √(t ^ 2 - 1) / 2 ≤ q) :
    0 ≤ ∫ θ in (0 : ℝ)..π / 2, horizontal t q θ := by
  rcases le_total t 1 with h | h
  · apply integral_nonneg pi_div_two_pos.le
    intro θ _
    have le := (mul_le_of_le_one_right ht (cos_le_one θ)).trans h
    rw [horizontal, credit, excess, max_eq_right (sub_nonpos.mpr le), zero_mul]
  let z := √(t ^ 2 - 1)
  have hz : 0 ≤ z := sqrt_nonneg _
  have he : z ^ 2 = t ^ 2 - 1 := sq_sqrt (by nlinarith only [h])
  have hroot : √(1 + z ^ 2) = t := by rw [he, add_sub_cancel, sqrt_sq ht]
  have hc : t * cos (arctan z) = 1 := by rw [cos_arctan, hroot]; field_simp
  have hs : t * sin (arctan z) = z := by rw [sin_arctan, hroot]; field_simp
  rw [active ht (arctan_nonneg.mpr hz) (arctan_lt_pi_div_two z).le hc, hs]
  exact remainder h ht' hz he hq

theorem mean_correction (ht : 0 ≤ t) (ht' : t ≤ √2) (hq : √(t ^ 2 - 1) / 2 ≤ q) (α : ℝ) :
    0 ≤ mean (fun θ => correction q (t * |cos (θ + α)|) (t * |sin (θ + α)|)) := by
  let G (θ : ℝ) := correction q (t * |cos θ|) (t * |sin θ|)
  have period : Function.Periodic G (π / 2) := by
    intro θ
    simp only [G, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg, correction]
    exact add_comm _ _
  change 0 ≤ 2 / π * (∫ θ in (0 : ℝ)..π / 2, G (θ + α))
  rw [integral_comp_add_right, zero_add, add_comm _ α,
    period.intervalIntegral_add_eq α 0, zero_add]
  apply mul_nonneg (by positivity)
  have mirror : IntervalIntegrable (fun θ => horizontal t q (π / 2 - θ)) volume 0 (π / 2) :=
    Continuous.intervalIntegrable (by unfold horizontal credit excess; fun_prop) _ _
  have eq : (∫ θ in (0 : ℝ)..π / 2, G θ) =
      ∫ θ in (0 : ℝ)..π / 2, horizontal t q θ + horizontal t q (π / 2 - θ) := by
    apply integral_congr
    rw [uIcc_of_le pi_div_two_pos.le]
    intro θ h
    have hc := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π / 2)) (π / 2) from
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h.1, h.2⟩)
    have hs := sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (by linarith [pi_pos]))
    simp only [G, abs_of_nonneg hc, abs_of_nonneg hs, correction, horizontal,
      cos_pi_div_two_sub, sin_pi_div_two_sub]
  rw [eq, integral_add (integrable ..) mirror, integral_comp_sub_left, sub_self, sub_zero]
  exact add_nonneg (horizontal_nonneg ht ht' hq) (horizontal_nonneg ht ht' hq)

end SquarePacking.Piercing.Planar.Truncate
