module

public import SquarePacking.Deficiency.Thresholds.Basic
public import SquarePacking.Deficiency.Coefficients.Join
public import SquarePacking.Deficiency.Steps.Intervals

/-! # Moving the last failure to a larger grid

Any uniform bound on the increase in D gives a lower bound on the increase
in K. Overlapping two last failures gives the sharper two-variable bound.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Thresholds

open Steps

variable {d e r h : ℕ}

/-- A cost of at most h deletions for r more rows and columns. -/
theorem translate (hd : 1 ≤ d)
    (step : ∀ k : ℕ, 1 ≤ k → packingDeficiency (k + r) ≤ packingDeficiency k + h) :
    deletionThreshold d + r ≤ deletionThreshold (d + h) := by
  obtain ⟨pos, fail⟩ := (last_failure hd).1
  have moved := (step _ pos).trans (Nat.add_le_add_right fail h)
  have := lt_of_failure (by omega : 1 ≤ deletionThreshold d - 1 + r) moved
  omega

/-- No threshold occurs three times in succession. The ordinary join with
the empty side-one board needs no external geometry. -/
theorem add_two (hd : 1 ≤ d) : deletionThreshold d < deletionThreshold (d + 2) := by
  apply translate (r := 1) hd
  intro k hk
  simpa [Steps.one] using Coefficients.join hk (le_refl 1)

/-- The tilted column supplies a uniform bound at every increment. -/
theorem add (ct : CornerTest) (bt : ChainTest) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    deletionThreshold d + h - 1 ≤ deletionThreshold (d + h) := by
  rw [Nat.add_sub_assoc hh]
  apply translate hd
  intro k hk
  have := extend ct bt hk (h - 1)
  omega

theorem linear (ct : CornerTest) (bt : ChainTest) (d : ℕ) : d ≤ deletionThreshold d := by
  have base := two_le (le_refl 1)
  by_cases hd : 2 ≤ d
  · have bound := add ct bt (le_refl 1) (show 1 ≤ d - 1 by omega)
    rw [Nat.add_sub_of_le (by omega : 1 ≤ d)] at bound
    omega
  have := (spec d).1
  omega

/-- K − 2 is superadditive on positive deletion counts. Only the corner
test is needed to overlap the two boards. -/
theorem superadditive (ct : CornerTest) (hd : 1 ≤ d) (he : 1 ≤ e) :
    deletionThreshold d + deletionThreshold e ≤ deletionThreshold (d + e) + 2 := by
  by_cases a : 2 ≤ deletionThreshold d - 1
  · by_cases b : 2 ≤ deletionThreshold e - 1
    · have cost := (overlap ct a b).trans
        (Nat.add_le_add (last_failure hd).1.2 (last_failure he).1.2)
      have := lt_of_failure (by omega : 1 ≤ deletionThreshold d - 1 +
        (deletionThreshold e - 1) - 1) cost
      omega
    · have := monotone (Nat.le_add_right d e)
      omega
  · have := monotone (Nat.le_add_left e d)
    omega

/-- One strict packing below side r + 1 moves every last failure by r. -/
theorem increment (ct : CornerTest) (hd : 1 ≤ d) (he : 1 ≤ e)
    (cost : packingDeficiency (r + 1) ≤ e) :
    deletionThreshold d + r ≤ deletionThreshold (d + e) := by
  have := lt_of_failure (Nat.succ_pos r) cost
  have := superadditive ct hd he
  omega

/-- Reuse the same strict packing j times, including the initial board. -/
theorem multiples (ct : CornerTest) (he : 1 ≤ e) (cost : packingDeficiency (r + 1) ≤ e)
    {j : ℕ} (hj : 1 ≤ j) : r * j + 2 ≤ deletionThreshold (e * j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.mul_one, Nat.mul_one]
    exact lt_of_failure (Nat.succ_pos r) cost
  | succ j hj ih =>
    have bound := increment ct (Nat.mul_pos he hj) he cost
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

/-- Each whole block of e deletions contributes a bonus of b sides.
Use the tilted column once for any nonzero remainder. -/
theorem blocks (ct : CornerTest) (bt : ChainTest) (he : 1 ≤ e) (hd : e ≤ d)
    {b : ℕ} (cost : packingDeficiency (e + b + 1) ≤ e) :
    d + 1 + b * (d / e) ≤ deletionThreshold d := by
  have hj : 1 ≤ d / e := (Nat.le_div_iff_mul_le he).mpr (by simpa using hd)
  have bound := multiples ct he cost hj
  rw [Nat.add_mul] at bound
  rcases eq_or_lt_of_le (Nat.mul_div_le d e) with eq | lt
  · rw [eq] at bound
    omega
  · have step := add ct bt (Nat.mul_pos he hj) (Nat.sub_pos_of_lt lt)
    rw [Nat.add_sub_of_le lt.le] at step
    omega

end SquarePacking.Deficiency.Thresholds
