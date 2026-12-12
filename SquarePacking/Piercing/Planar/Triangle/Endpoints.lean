module

public import SquarePacking.Piercing.Planar.Triangle.Curves
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Endpoint checks for the upper-area branch

At each endpoint the first three numbers bound √(2A) from below at
D, the nonnegative-charge threshold, and the positive-charge threshold.
The final two bound H and √(2H). Every comparison is over exact rationals.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real
namespace Table

def approx (b q x A : ℝ) := B x A + (b - q * x) - 2 * F A

def Row (b q k x : ℝ) : Prop :=
  0.580 < approx b q x (D x) ∧
  0.580 < approx b q x (nonnegThreshold x) ∧
  0.567 < approx b q x (positiveThreshold x) ∧
  k < approx b q x (H x)

private theorem bound_F {r A : ℝ} (hr : 0 ≤ r) (hs : r ^ 2 ≤ 2 * A) :
    F A ≤ (max (1 - r) 0) ^ 2 := by
  have le := (le_sqrt hr (by linarith only [sq_nonneg r, hs])).mpr hs
  exact pow_le_pow_left₀ (le_max_right ..) (max_le_max (sub_le_sub_left le _) le_rfl) 2

private theorem endpoint {x A b q k : ℝ} (r : ℝ) (hr : 0 ≤ r) (hs : r ^ 2 ≤ 2 * A)
    (check : k < B x A + (b - q * x) - 2 * (max (1 - r) 0) ^ 2) :
    k < approx b q x A := by
  unfold approx
  linarith only [check, bound_F hr hs]

private theorem endpoint_H {x b q k : ℝ} (h r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hh : h ^ 2 ≤ (1 + x) * (3 - x) / 16) (hr : 0 ≤ r) (hs : r ^ 2 ≤ 2 * h)
    (check : k < h + 2 * g 1 + (b - q * x) - 2 * (max (1 - r) 0) ^ 2) :
    k < approx b q x (H x) := by
  have le : h ≤ H x := le_of_sq_le_sq (by rwa [H_sq hx hx']) (H_pos hx hx').le
  rw [approx, B_at_H hx hx']
  linarith only [le, check, bound_F hr (hs.trans (by linarith only [le] : 2 * h ≤ 2 * H x))]

private theorem row {x b q k : ℝ} (d m p h r : ℝ)
    (hd : 0 ≤ d) (hd' : d ^ 2 ≤ 2 * D x)
    (dval : 0.580 < B x (D x) + (b - q * x) - 2 * (max (1 - d) 0) ^ 2)
    (hm : 0 ≤ m) (hm' : m ^ 2 ≤ 2 * nonnegThreshold x)
    (mval : 0.580 < B x (nonnegThreshold x) + (b - q * x) - 2 * (max (1 - m) 0) ^ 2)
    (hp : 0 ≤ p) (hp' : p ^ 2 ≤ 2 * positiveThreshold x)
    (pval : 0.567 < B x (positiveThreshold x) + (b - q * x) - 2 * (max (1 - p) 0) ^ 2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hh : h ^ 2 ≤ (1 + x) * (3 - x) / 16)
    (hr : 0 ≤ r) (hs : r ^ 2 ≤ 2 * h)
    (hval : k < h + 2 * g 1 + (b - q * x) - 2 * (max (1 - r) 0) ^ 2) : Row b q k x :=
  ⟨endpoint _ hd hd' dval, endpoint _ hm hm' mval, endpoint _ hp hp' pval,
    endpoint_H h r hx hx' hh hr hs hval⟩

theorem row1a : Row 0.042 0.169 0.555 0 := by
  apply row 0.7874 0.88994 0.91104 0.43301 0.9306 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row1b : Row 0.042 0.169 0.555 0.11 := by
  apply row 0.82559 0.90477 0.92838 0.44776 0.94631 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row2a : Row 0.0346 0.099 0.555 0.11 := by
  apply row 0.82559 0.90477 0.92838 0.44776 0.94631 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row2b : Row 0.0346 0.099 0.555 0.25 := by
  apply row 0.87177 0.9233 0.95 0.46351 0.96281 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row3a : Row 0.0196 0.038 0.555 0.25 := by
  apply row 0.87177 0.9233 0.95 0.46351 0.96281 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row3b : Row 0.0196 0.038 0.555 0.44 := by
  apply row 0.9308 0.94788 0.97857 0.48 0.97979 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row4a : Row 0 0 0.567 0.44 := by
  apply row 0.9308 0.94788 0.97857 0.48 0.97979 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row4b : Row 0 0 0.567 0.5 := by
  apply row 0.94868 0.95551 0.98742 0.48412 0.98399 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

theorem row5b : Row 0 0 0.567 1 := by
  apply row 0.94868 1.01685 1.0583 0.5 1 <;>
    norm_num [D, nonnegThreshold, positiveThreshold, B, g_one, min_def, max_def] <;>
    field_simp <;> linarith only [pi_gt_d6, pi_lt_d4]

end Table

end SquarePacking.Piercing.Planar
