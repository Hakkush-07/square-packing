module

public import SquarePacking.Finite.SevenDeletions.Projection
import Mathlib.Tactic.Linarith

/-! # Unit squares in strips of width below two

Use k = n − 2 for the number of interior tiles. The variable x is the
smaller absolute slope of the alternating separating normals. -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real Finite.SevenDeletions.Projection

def alpha (W : ℝ) := 1 - W / 2

def span (x : ℝ) := x + 1 / x

def step (W x : ℝ) := √(span x ^ 2 + 2 * span x) - W / 2 * span x

def height (k : ℕ) (W x : ℝ) := 2 + 2 * alpha W * x + k * step W x

/-- Both slope magnitudes agree at 45 degrees. -/
def zigzag (k : ℕ) (W : ℝ) := 4 - W + k * (2 * √2 - W)

def threshold (k : ℕ) := 2 * √2 - 1 + (3 - 2 * √2) / (k + 1 : ℝ)

def fold (a : ℝ) := min |a| (1 / |a|)

def parity (a : ℝ) := if |a| ≤ 1 then |a| - 1 else 1 - 1 / |a|

def floorCost (W x : ℝ) := if x = 0 then 1 else min 1 (step W x)

def cost (W a b θ : ℝ) :=
  radius θ (a, 1) + radius θ (b, 1) + (radius θ (1, 0) - W / 2) * |a - b|

/-- The two alternatives in the height formula, with a witness slope in
the even case. The odd case forces x = 1. -/
def Admissible (k : ℕ) (W H : ℝ) : Prop :=
  (k : ℝ) + 2 ≤ H ∨ ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (Odd k → x = 1) ∧ height k W x ≤ H

theorem step_one (W : ℝ) : step W 1 = 2 * √2 - W := by
  have he : √((1 + 1 / 1 : ℝ) ^ 2 + 2 * (1 + 1 / 1)) = 2 * √2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold step span
  rw [he]
  ring

theorem height_one (k : ℕ) (W : ℝ) : height k W 1 = zigzag k W := by
  rw [height, step_one, alpha, zigzag]
  ring

theorem fold_bounds (a : ℝ) : 0 ≤ fold a ∧ fold a ≤ 1 ∧ fold a ≤ |a| := by
  refine ⟨le_min (abs_nonneg _) (by positivity), ?_, min_le_left _ _⟩
  unfold fold
  rcases le_total |a| 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num))

theorem parity_bound (a : ℝ) : 1 ≤ |a| - parity a := by
  unfold parity
  split
  · linarith
  · have h : 0 < |a| := by linarith
    field_simp
    nlinarith [sq_nonneg (|a| - 1)]

theorem threshold_spec {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ threshold k ∧ threshold k < 2 ∧ zigzag k (threshold k) = (k : ℝ) + 2 := by
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have lo : 1 < √2 := by nlinarith [sqrt_nonneg 2]
  have hi : √2 < 3 / 2 := by nlinarith
  have e : 0 < (k : ℝ) + 1 := by positivity
  have m := (div_mul_cancel₀ (3 - 2 * √2) e.ne')
  have a : 0 < (3 - 2 * √2) / (k + 1 : ℝ) := div_pos (by linarith) e
  unfold zigzag threshold
  refine ⟨by linarith, ?_, by linarith⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [m, a, hk', mul_pos a (show 0 < (k : ℝ) by linarith)]

end SquarePacking.Narrow
