module

public import SquarePacking.WastedSpace.FourAngles.Rows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Extremal coordinates of a nonempty tilted row -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

/-- Start of the last tile. We use this formula only for nonempty rows. -/
def lastStart (i : ℕ) :=
  l.P + l.offset i + ((f.m : ℝ) - l.omitted i - 1) * l.step

def rightEdge (i : ℕ) :=
  (1 - f.t * l.σ) * l.lastStart i + (l.C - f.t * l.P) - f.t * (i * l.pitch)

/-- On the right we also need space for the sloping columns. -/
def reserve (i : ℕ) : ℝ := if l.left then 0 else l.omitted i * f.D

/-- Width needed by a nonempty row, including all columns alongside it. -/
def RowClearance (W : ℝ) : Prop :=
  ∀ i < l.b, l.omitted i < f.m → l.rightEdge i + l.reserve i ≤ W

def rowTop (σ' : ℝ) (i : ℕ) :=
  (i + 1) * l.pitch + 2 * f.t +
    max ((l.σ - σ') * l.offset i) ((l.σ - σ') * (l.lastStart i + l.C))

variable {i j : ℕ} {z : Point}

theorem row_height (h : z ∈ (l.row i j).openTile) :
    i * l.pitch < l.Y z ∧ l.Y z < (i + 1) * l.pitch + 2 * f.t := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := l.row_coords h
  have e : l.Y z = i * l.pitch + u * l.C * l.shear + v * l.width := by
    unfold Y width
    rw [hx, hy]
    unfold σ
    linear_combination -u * l.sin_eq
  have a := mul_nonneg (mul_pos hu l.cp).le l.shear_nn
  have b := mul_le_of_le_one_left l.shear_nn
    ((mul_le_of_le_one_left l.cp.le hU.le).trans l.cle)
  have wp := zero_lt_one.trans_le l.width_lo
  constructor
  · linarith only [e, a, mul_pos hv wp]
  · linarith only [e, b, l.shear_le, f.ht, mul_lt_mul_of_pos_right hV wp, l.width_pitch]

theorem row_edges (slot : l.omitted i + j < f.m) (h : z ∈ (l.row i j).openTile) :
    (l.offset i : ℝ) < z.1 ∧ z.1 < l.lastStart i + l.C ∧ f.X z < l.rightEdge i := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := l.row_coords h
  have count : (l.omitted i : ℝ) + j + 1 ≤ f.m := by exact_mod_cast slot
  have bound : l.start i j ≤ l.lastStart i := by
    unfold start lastStart
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) l.step_pos.le) _
  refine ⟨?_, ?_, ?_⟩
  · unfold start at hx
    linarith only [hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) l.step_pos.le,
      mul_pos hu l.cp, mul_lt_mul_of_pos_right hV l.pp]
  · linarith only [hx, bound, mul_lt_mul_of_pos_right hU l.cp, mul_pos hv l.pp]
  · have pos : 0 < l.C - f.t * l.P := by
      have hc := l.clo
      unfold Frame.c at hc
      linarith only [hc, mul_le_of_le_one_right f.ht.le l.ple, f.small]
    unfold Frame.X rightEdge
    rw [hx,hy]
    linarith only [mul_le_mul_of_nonneg_left bound l.det_pos.le, mul_lt_mul_of_pos_right hU pos,
      mul_pos hv (add_pos l.pp (mul_pos f.ht l.cp))]

theorem row_below (σ' : ℝ) (slot : l.omitted i + j < f.m) (h : z ∈ (l.row i j).openTile) :
    z.2 - σ' * z.1 < l.rowTop σ' i := by
  obtain ⟨a,b,_⟩ := l.row_edges slot h
  have line : (l.σ - σ') * z.1 ≤
      max ((l.σ - σ') * l.offset i) ((l.σ - σ') * (l.lastStart i + l.C)) := by
    rcases le_total (l.σ - σ') 0 with neg | pos
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left a.le neg)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left b.le pos)
  have height := (l.row_height h).2
  unfold Y at height
  unfold rowTop
  linarith only [height, line]

end Layer

end SquarePacking.WastedSpace.FourAngles
