module

public import SquarePacking.WastedSpace.FourAngles.RowBounds
public import SquarePacking.WastedSpace.FourAngles.ColumnBounds
import Mathlib.Tactic.Linarith

/-! # One square per slot in an ordinary layer -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

variable {W : ℝ} {i j r k : ℕ} {z : Point}

/-- Earlier rows are below the foot of the column. From its first index
onwards the column is in the space vacated by the omitted slots. -/
theorem row_column (clear : l.RowClearance W) (hi : i < l.b) (slot : l.omitted i + j < f.m)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.column W r k).openTile) : False := by
  by_cases hr : r < l.omitted i
  · obtain ⟨x,_,edge⟩ := l.row_edges slot a
    have gap : (r : ℝ) + 1 ≤ l.omitted i := by exact_mod_cast hr
    cases side : l.left
    · obtain ⟨u,v,_,hU,_,_,hx,_,_⟩ := l.sloping_coords side b
      have avail := clear i hi (by omega)
      simp only [reserve, side, Bool.false_eq_true, ite_false] at avail
      have s : r + u < (l.omitted i : ℝ) := by linarith only [gap, hU]
      linarith only [hx, avail, edge, mul_lt_mul_of_pos_right s (zero_lt_one.trans_le f.Dlo)]
    · obtain ⟨u,v,_,hU,_,_,hx,_⟩ := l.upright_coords side b
      rw [offset, ite_eq_left side] at x
      linarith only [gap, hx, x, hU]
  · have before : i < l.first r := lt_of_not_ge (mt l.omitted_iff.mpr hr)
    have gap : (i : ℝ) + 1 ≤ l.first r := by exact_mod_cast before
    have foot := l.column_above b
    unfold base at foot
    linarith only [(l.row_height a).2, foot, f.ht, mul_le_mul_of_nonneg_right gap l.pitch_pos.le]

/-- Enumerate by the original b × m rectangle. Row i keeps its last
slots, and the others are reassigned to positions in the stacks. -/
def tile (W : ℝ) (i j : ℕ) :=
  if j < l.omitted i then l.column W j (i - l.first j) else l.row i (j - l.omitted i)

theorem tile_angle (W : ℝ) (i j : ℕ) : (l.tile W i j).angle ∈ angles f := by
  unfold tile
  split
  · unfold column
    split <;> simp [angles, tileAt]
  · exact l.angle_mem

theorem tile_unique (clear : l.RowClearance W) (hi : i < l.b) (hj : j < f.m)
    (hk : k < l.b) (hr : r < f.m) (a : z ∈ (l.tile W i j).openTile)
    (b : z ∈ (l.tile W k r).openTile) : i = k ∧ j = r := by
  unfold tile at a b
  split at a <;> split at b
  · rename_i jcol rcol
    obtain ⟨eq,eq'⟩ := l.column_unique a b
    subst r
    have i₀ := l.omitted_iff.mp jcol
    have k₀ := l.omitted_iff.mp rcol
    exact ⟨by omega, rfl⟩
  · exact (l.row_column clear hk (by omega) b a).elim
  · exact (l.row_column clear hi (by omega) a b).elim
  · obtain ⟨eq,eq'⟩ := l.row_unique a b
    subst k
    exact ⟨rfl, by omega⟩

end Layer

end SquarePacking.WastedSpace.FourAngles
