module

public import SquarePacking.Deficiency.StripCover.Snap
public import SquarePacking.Deficiency.StripCover.Means
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local tile data before averaging

The entry and exit of a tile use the same row number. Control the
exit using the preliminary travel b. Snapping may move its nominal
height but never changes the tile or the entry phase.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

/-- Only a strip of N+1 tiles per column is required, with a grid
column on either side. Column i runs from x=i−1 to x=i. -/
structure Layout (k N : ℕ) where
  F : Route
  q : ℕ → ℕ → UnitSquare
  m : ℝ
  small : m ≤ 1 / 4
  B : ℝ
  nn : 0 ≤ B
  d : ℕ → ℝ
  near : ∀ i < k, ∀ j ≤ N, |slope (q (i + 1) j) - F.b (i + 1)| ≤ d i
  left : ∀ j ≤ N, faceX (q 0 j) 1 = 0 ∧ slope (q 0 j) = 0
  right : ∀ j ≤ N, faceX (q (k + 1) j) (-1) = k ∧ slope (q (k + 1) j) = 0
  disjoint : ∀ i ≤ k, ∀ j ≤ N, ∀ l ≤ N, Disjoint (q i j).openTile (q (i + 1) l).openTile
  exit : ∀ i ≤ k, ∀ j ≤ N, Facing (q i j) 1 i
    (F.base i + Window.center (F.phase i) j + F.b i) m (F.ε i)
  entry : ∀ i ≤ k, ∀ j ≤ N, Facing (q (i + 1) j) (-1) i
    (F.base (i + 1) + Window.center (F.phase (i + 1)) j) m (F.ε i)
  positions : ∀ i ≤ k, (∑ j ∈ Finset.range (N + 1),
    (|faceX (q (i + 1) j) (-1) - i| + |slope (q (i + 1) j)|)) ≤ B

private theorem move_face {q : UnitSquare} {σ X Y Y' m ε r : ℝ}
    (A : Facing q σ X Y m ε) (cost : ε + |Y' - Y| ≤ r) : Facing q σ X Y' m r := by
  have h : ε ≤ r := (le_add_of_nonneg_right (abs_nonneg _)).trans cost
  refine ⟨A.cos_pos, A.close, (abs_sub_le _ Y _).trans ?_, A.trim.trans h⟩
  rw [abs_sub_comm Y]
  exact (add_le_add A.height le_rfl).trans cost

theorem inclination_le_slope (q : UnitSquare) : q.inclination ≤ |slope q| := by
  have h := Real.le_tan q.inclination_nonneg
    (q.inclination_le.trans_lt (by linarith [Real.pi_pos]))
  rw [← q.abs_signedAngle] at h ⊢
  unfold slope
  rcases le_total 0 q.signedAngle with pos | neg
  · rw [abs_of_nonneg pos] at h ⊢
    exact h.trans (le_abs_self _)
  rw [abs_of_nonpos neg] at h ⊢
  rw [Real.tan_neg] at h
  exact h.trans (neg_le_abs _)

namespace Layout

variable {k N : ℕ} (D : Layout k N)

def stack (i : ℕ) : Stack where
  phase := D.F.phase i
  reduced := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  tile := D.q i

theorem pair (i : ℕ) (hi : i ≤ k) :
    Interface (D.stack i) (D.stack (i + 1)) N i D.m (D.F.step i).trim := by
  refine ⟨D.small, (D.F.step i).pos, D.F.width i, D.disjoint i hi,
    D.F.base (i + 1), ?_, ?_⟩
  · intro j hj
    apply move_face (D.exit i hi j hj)
    change D.F.ε i + |D.F.base (i + 1) + Window.center (D.F.phase i) j -
      (D.F.base i + Window.center (D.F.phase i) j + D.F.b i)| ≤ _
    rw [D.F.base_succ, Route.travel, show D.F.base i + (D.F.b i + (D.F.step i).adjust) +
      Window.center (D.F.phase i) j - (D.F.base i + Window.center (D.F.phase i) j + D.F.b i) =
      (D.F.step i).adjust by ring]
    exact (D.F.step i).room
  intro j hj
  apply move_face (D.entry i hi j hj)
  have b := (D.F.step i).room
  change D.F.ε i + |D.F.base (i + 1) + Window.center (D.F.phase (i + 1)) j -
    (D.F.base (i + 1) + Window.center (D.F.phase (i + 1)) j)| ≤ _
  rw [sub_self, abs_zero, add_zero]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans b

theorem slopes_le (i : ℕ) (hi : i ≤ k + 1) : (D.stack i).slopes N ≤ D.B := by
  cases i with
  | zero =>
    have eq (j) (hj : j ∈ Finset.range (N + 1)) : |slope ((D.stack 0).tile j)| = 0 :=
      abs_eq_zero.mpr (D.left j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2
    rw [Stack.slopes, Finset.sum_eq_zero eq]
    exact D.nn
  | succ i =>
    exact (Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (abs_nonneg _)).trans
      (D.positions i (Nat.le_of_succ_le_succ hi))

end Layout

end SquarePacking.Deficiency.StripCover
