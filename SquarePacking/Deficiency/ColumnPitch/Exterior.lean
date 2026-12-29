module

public import SquarePacking.Deficiency.ColumnPitch.Selection
public import SquarePacking.Geometry.ExteriorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completing the array by the two exterior grid columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k a h N : ℕ} {P : Packing (Fin n) k k}
  {D : Band P} {Y ζ : ℝ} {R : D.Room a h N Y ζ}

private theorem grid_angle (z : ℤ × ℤ) : (gridSquare z).signedAngle = 0 :=
  abs_eq_zero.mp (by simp)

private theorem grid_slope (z : ℤ × ℤ) : slope (gridSquare z) = 0 := by
  simp [StripCover.slope, grid_angle]

private theorem grid_face (z : ℤ × ℤ) (σ : ℝ) :
    faceX (gridSquare z) σ = (z.1 : ℝ) + 1 / 2 + σ / 2 := by
  rw [faceX, grid_angle, Real.cos_zero, mul_one]
  rfl

private theorem grid_facing {F : Route} {i : ℕ} {x : ℤ} {X m ε σ : ℝ} (r : ℕ)
    (v : F.v i = 0) (side : (x : ℝ) + 1 / 2 + σ / 2 = X)
    (nm : 0 ≤ m) (ne : 0 ≤ ε) :
    Facing (gridSquare (x, label F i r)) σ X (height F i r) m ε := by
  refine ⟨by simp [grid_angle], ?_, ?_, ?_⟩
  · rw [grid_face, grid_slope, abs_zero, add_zero]
    change |(x : ℝ) + 1 / 2 + σ / 2 - X| ≤ m
    rwa [side, sub_self, abs_zero]
  · rw [faceY, grid_angle, Real.sin_zero, mul_zero, add_zero, height, label_height, v,
      zero_add]
    change |((label F i r : ℝ) + 1 / 2) - _| ≤ _
    rwa [sub_self, abs_zero]
  · simpa [grid_angle] using ne

namespace Selection

variable (S : Selection R) {j : ℕ}

def array : ℕ → ℕ → UnitSquare
  | 0, r => gridSquare (-1, label S.route 0 r)
  | j + 1, r => if j < k then P.tile (S.tile j r) else gridSquare (k, label S.route (k + 1) r)

theorem interior (hj : j < k) (r : ℕ) :
    S.array (j + 1) r = P.tile (S.tile j r) := by
  simp [array, hj]

theorem exterior (r : ℕ) :
    S.array (k + 1) r = gridSquare (k, label S.route (k + 1) r) := by
  simp [array]

theorem left (r : ℕ) : faceX (S.array 0 r) 1 = 0 ∧ slope (S.array 0 r) = 0 := by
  rw [array, grid_face, grid_slope]
  norm_num

theorem right (r : ℕ) : faceX (S.array (k + 1) r) (-1) = k ∧ slope (S.array (k + 1) r) = 0 := by
  rw [S.exterior, grid_face, grid_slope]
  push_cast
  exact ⟨by ring, rfl⟩

theorem first_exit (r : ℕ) :
    Facing (S.array 0 r) 1 0 (height S.route 0 r + S.route.b 0) (4 * D.m) (S.route.ε 0) := by
  rw [array, show S.route.b 0 = 0 from pad_left k D.b, add_zero]
  exact grid_facing r (pad_left k S.v) (by norm_num) (by linarith [D.nm]) (S.route.pos 0).le

theorem last_entry (r : ℕ) :
    Facing (S.array (k + 1) r) (-1) k (height S.route (k + 1) r) (4 * D.m) (S.route.ε k) := by
  rw [S.exterior]
  exact grid_facing r (pad_right k S.v) (by push_cast; ring) (by linarith [D.nm]) (S.route.pos k).le

theorem disjoint (hj : j ≤ k) {r s : ℕ} (hr : r ≤ N) (hs : s ≤ N) :
    Disjoint (S.array j r).openTile (S.array (j + 1) s).openTile := by
  have pos : 0 < k := by
    have : (0 : ℝ) < k := by
      linarith only [D.bottom, D.top, R.lower, R.upper, Nat.cast_nonneg (α := ℝ) h]
    exact_mod_cast this
  cases j with
  | zero =>
    rw [array, S.interior pos, gridSquare_open]
    apply disjoint_left.mpr
    intro p h₁ h₂
    have left := h₁.1.2
    norm_num at left
    exact (P.openTile_subset _ h₂).1.1.not_ge left.le
  | succ j =>
    rw [S.interior hj]
    rcases lt_or_eq_of_le hj with lt | eq
    · rw [S.interior lt]
      exact P.disjoint (S.different hj hr lt hs (by omega))
    rw [eq, S.exterior, gridSquare_open]
    apply disjoint_left.mpr
    intro p h₁ h₂
    have right := h₂.1.1
    push_cast at right
    exact (P.openTile_subset _ h₁).1.2.not_ge right.le

end Selection

end SquarePacking.Deficiency.ColumnPitch
