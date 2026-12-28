module

public import SquarePacking.WastedSpace.ThreeAngles.Rows
public import SquarePacking.WastedSpace.ThreeAngles.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The edge tests for each nonempty row and column -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

namespace Layer

variable {F : Layout} (l : Layer F)

/-- Start of the last tile. We use this formula only for nonempty rows. -/
def lastStart (i : ℕ) :=
  l.P + l.offset i + ((F.pos.m : ℝ) - l.omitted i - 1) * l.step

def rightEdge (i : ℕ) :=
  (1 - F.neg.t * l.σ) * l.lastStart i + (l.C - F.neg.t * l.P) - F.neg.t * (i * l.pitch)

/-- On the right we also need space for the sloping columns. -/
def reserve (i : ℕ) : ℝ := if l.left then 0 else l.omitted i * F.neg.D

/-- Width needed by a nonempty row, including all columns alongside it. -/
def RowClearance (W : ℝ) : Prop :=
  ∀ i < l.b, l.omitted i < F.pos.m → l.rightEdge i + l.reserve i ≤ W

def rowTop (σ' : ℝ) (i : ℕ) :=
  (i + 1) * l.pitch + 2 * F.neg.t +
    max ((l.σ - σ') * l.offset i) ((l.σ - σ') * (l.lastStart i + l.C))

variable {i j : ℕ} {z : Point}

theorem row_height (h : z ∈ (l.row i j).openTile) :
    i * l.pitch < l.Y z ∧ l.Y z < (i + 1) * l.pitch + 2 * F.neg.t := by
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
  · linarith only [e, b, l.shear_le, F.q_le, F.neg.ht, mul_lt_mul_of_pos_right hV wp, l.width_pitch]

theorem row_edges (slot : l.omitted i + j < F.pos.m) (h : z ∈ (l.row i j).openTile) :
    (l.offset i : ℝ) < z.1 ∧ z.1 < l.lastStart i + l.C ∧ F.neg.X z < l.rightEdge i := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := l.row_coords h
  have count : (l.omitted i : ℝ) + j + 1 ≤ F.pos.m := by exact_mod_cast slot
  have bound : l.start i j ≤ l.lastStart i := by
    unfold start lastStart
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) l.step_pos.le) _
  refine ⟨?_, ?_, ?_⟩
  · unfold start at hx
    linarith only [hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) l.step_pos.le,
      mul_pos hu l.cp, mul_lt_mul_of_pos_right hV l.pp]
  · linarith only [hx, bound, mul_lt_mul_of_pos_right hU l.cp, mul_pos hv l.pp]
  · have pos : 0 < l.C - F.neg.t * l.P := by
      have hc : F.pos.c ≤ l.C := le_rfl
      unfold Frame.c at hc
      linarith only [hc, mul_le_of_le_one_right F.neg.ht.le l.ple, F.neg.small, F.q_le]
    unfold Frame.X rightEdge
    rw [hx,hy]
    linarith only [mul_le_mul_of_nonneg_left bound l.det_pos.le, mul_lt_mul_of_pos_right hU pos,
      mul_pos hv (add_pos l.pp (mul_pos F.neg.ht l.cp))]

theorem row_below (σ' : ℝ) (slot : l.omitted i + j < F.pos.m) (h : z ∈ (l.row i j).openTile) :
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

namespace Layer

variable {F : Layout} (l : Layer F)

/-- Sufficient width at the foot of a column. On the right we use the
identity (1 − tσ)x = X + tY, including in the last slot where X may be negative. -/
def columnWidth (j : ℕ) :=
  if l.left then (j + 1) - F.neg.t * (l.σ * (j + 1) + l.base j)
  else (j + 1) * F.neg.D - F.neg.t * l.base j

def columnTop (W σ' : ℝ) (j : ℕ) :=
  if l.left then l.base j + l.σ + (l.σ - σ') * j + (l.b - (l.first j : ℝ))
  else l.base j + (l.σ - σ') * l.cornerX W j + (F.neg.t + σ') * F.neg.C +
    (l.b - (l.first j : ℝ)) * F.neg.C * (1 - F.neg.t * σ')

variable {W σ' : ℝ} {j k : ℕ} {z : Point}

theorem column_edges (wide : l.columnWidth j ≤ W) (h : z ∈ (l.column W j k).openTile) :
    0 < z.1 ∧ F.neg.X z < W := by
  have above := l.column_above h
  unfold Y at above
  unfold columnWidth at wide
  cases side : l.left
  · simp only [side, Bool.false_eq_true, ite_false] at wide
    obtain ⟨u,v,hu,hU,_,_,hx,_,_⟩ := l.sloping_coords side h
    have dp := zero_lt_one.trans_le F.neg.Dlo
    have lower := mul_lt_mul_of_pos_right hU dp
    have upper := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hu) dp
    refine ⟨pos_of_mul_pos_right ?_ l.det_pos.le, by linarith only [upper, hx]⟩
    unfold Frame.X at hx
    linarith only [wide, hx, lower, mul_lt_mul_of_pos_left above F.neg.ht]
  · rw [ite_eq_left side] at wide
    obtain ⟨u,v,hu,hU,hv,_,hx,hy⟩ := l.upright_coords side h
    unfold Frame.X
    rw [hx,hy]
    exact ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hu,
      by linarith only [wide, hU,
        mul_pos F.neg.ht (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hv)]⟩

theorem column_below (lo : 0 ≤ σ') (det : 0 < 1 - F.neg.t * σ')
    (idx : l.first j + k < l.b) (h : z ∈ (l.column W j k).openTile) :
    z.2 - σ' * z.1 < l.columnTop W σ' j := by
  have count : (l.first j : ℝ) + k + 1 ≤ l.b := by exact_mod_cast idx
  unfold columnTop
  cases side : l.left
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨u,v,_,hU,_,hV,_,hx,hy⟩ := l.sloping_coords side h
    have len : k + v < (l.b : ℝ) - l.first j := by linarith only [hV,count]
    have a := mul_lt_mul_of_pos_right hU (mul_pos (add_pos_of_pos_of_nonneg F.neg.ht lo) F.neg.Cp)
    have b := mul_lt_mul_of_pos_right len (mul_pos F.neg.Cp det)
    rw [hx,hy,cornerY]
    linarith only [a,b]
  · rw [ite_eq_left rfl]
    obtain ⟨u,v,hu,_,_,hV,hx,hy⟩ := l.upright_coords side h
    rw [hx,hy]
    linarith only [count, hV, mul_nonneg lo hu.le]

end Layer

end SquarePacking.WastedSpace.ThreeAngles
