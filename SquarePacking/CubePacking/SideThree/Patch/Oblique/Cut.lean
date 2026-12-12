module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

/-! # Dyadic subdivision for homogeneous Bernstein coefficients

Use the basis xⁱ (1-x)^(d-i) without binomial factors. Substitution of
x/2 or (1+x)/2 and multiplication by 2^d give integer coefficients again.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

noncomputable def basis (n : ℕ) (i : Fin n) (x : ℝ) := x^i.val * (1 - x)^(n - 1 - i.val)
noncomputable def univariate {n : ℕ} (p : Coeff n) (x : ℝ) :=
  ∑ i, (p i : ℝ) * basis n i x

noncomputable def half (r : Bool) (u : ℝ) : ℝ := if r then (1 + u) / 2 else u / 2

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut2_eq (r : Bool) (p : Coeff 3) (u : ℝ) :
    univariate (cut2 r p) u = 4 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut2, half] <;> ring

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut4_eq (r : Bool) (p : Coeff 5) (u : ℝ) :
    univariate (cut4 r p) u = 16 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut4, half] <;> ring

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut8_eq (r : Bool) (p : Coeff 9) (u : ℝ) :
    univariate (cut8 r p) u = 256 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut8, half] <;> ring

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
