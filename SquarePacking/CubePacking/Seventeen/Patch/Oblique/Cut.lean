module

public import SquarePacking.CubePacking.Seventeen.Patch.Vertices

/-! # Dyadic subdivision for homogeneous Bernstein coefficients

Use the basis xⁱ (1-x)^(d-i) without binomial factors. Substitution of
x/2 or (1+x)/2 and multiplication by 2^d give integer coefficients again.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

abbrev Coeff (n : ℕ) := Fin n → ℤ

noncomputable def basis (n : ℕ) (i : Fin n) (x : ℝ) := x^i.val * (1 - x)^(n - 1 - i.val)
noncomputable def univariate {n : ℕ} (p : Coeff n) (x : ℝ) :=
  ∑ i, (p i : ℝ) * basis n i x

noncomputable def half (r : Bool) (u : ℝ) : ℝ := if r then (1 + u) / 2 else u / 2

def cut2 (r : Bool) (p : Coeff 3) : Coeff 3 := fun i =>
  match r, i with
  | false, 0 => 4 * p 0
  | false, 1 => 4 * p 0 + 2 * p 1
  | false, 2 => p 0 + p 1 + p 2
  | true, 0 => p 0 + p 1 + p 2
  | true, 1 => 2 * p 1 + 4 * p 2
  | true, 2 => 4 * p 2

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut2_eq (r : Bool) (p : Coeff 3) (u : ℝ) :
    univariate (cut2 r p) u = 4 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut2, half] <;> ring

def cut4 (r : Bool) (p : Coeff 5) : Coeff 5 := fun i =>
  match r, i with
  | false, 0 => 16 * p 0
  | false, 1 => 32 * p 0 + 8 * p 1
  | false, 2 => 24 * p 0 + 12 * p 1 + 4 * p 2
  | false, 3 => 8 * p 0 + 6 * p 1 + 4 * p 2 + 2 * p 3
  | false, 4 => p 0 + p 1 + p 2 + p 3 + p 4
  | true, 0 => p 0 + p 1 + p 2 + p 3 + p 4
  | true, 1 => 2 * p 1 + 4 * p 2 + 6 * p 3 + 8 * p 4
  | true, 2 => 4 * p 2 + 12 * p 3 + 24 * p 4
  | true, 3 => 8 * p 3 + 32 * p 4
  | true, 4 => 16 * p 4

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut4_eq (r : Bool) (p : Coeff 5) (u : ℝ) :
    univariate (cut4 r p) u = 16 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut4, half] <;> ring

def cut8 (r : Bool) (p : Coeff 9) : Coeff 9 := fun i =>
  match r, i with
  | false, 0 => 256 * p 0
  | false, 1 => 1024 * p 0 + 128 * p 1
  | false, 2 => 1792 * p 0 + 448 * p 1 + 64 * p 2
  | false, 3 => 1792 * p 0 + 672 * p 1 + 192 * p 2 + 32 * p 3
  | false, 4 => 1120 * p 0 + 560 * p 1 + 240 * p 2 + 80 * p 3 + 16 * p 4
  | false, 5 => 448 * p 0 + 280 * p 1 + 160 * p 2 + 80 * p 3 + 32 * p 4 + 8 * p 5
  | false, 6 => 112 * p 0 + 84 * p 1 + 60 * p 2 + 40 * p 3 + 24 * p 4 + 12 * p 5 + 4 * p 6
  | false, 7 => 16 * p 0 + 14 * p 1 + 12 * p 2 + 10 * p 3 + 8 * p 4 + 6 * p 5 + 4 * p 6 + 2 * p 7
  | false, 8 => p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8
  | true, 0 => p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8
  | true, 1 => 2 * p 1 + 4 * p 2 + 6 * p 3 + 8 * p 4 + 10 * p 5 + 12 * p 6 + 14 * p 7 + 16 * p 8
  | true, 2 => 4 * p 2 + 12 * p 3 + 24 * p 4 + 40 * p 5 + 60 * p 6 + 84 * p 7 + 112 * p 8
  | true, 3 => 8 * p 3 + 32 * p 4 + 80 * p 5 + 160 * p 6 + 280 * p 7 + 448 * p 8
  | true, 4 => 16 * p 4 + 80 * p 5 + 240 * p 6 + 560 * p 7 + 1120 * p 8
  | true, 5 => 32 * p 5 + 192 * p 6 + 672 * p 7 + 1792 * p 8
  | true, 6 => 64 * p 6 + 448 * p 7 + 1792 * p 8
  | true, 7 => 128 * p 7 + 1024 * p 8
  | true, 8 => 256 * p 8

set_option maxHeartbeats 1500000 in
-- Expand both substitutions in the unnormalised Bernstein basis.
theorem cut8_eq (r : Bool) (p : Coeff 9) (u : ℝ) :
    univariate (cut8 r p) u = 256 * univariate p (half r u) := by
  cases r <;> norm_num [univariate, Fin.sum_univ_succ, basis, cut8, half] <;> ring

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
