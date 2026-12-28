module

public import SquarePacking.WastedSpace.FourAngles.Columns
import Mathlib.Tactic.Linarith

/-! # Side and top bounds at the ends of the columns -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

/-- Sufficient width at the foot of a column. On the right we use the
identity (1 − tσ)x = X + tY, including in the last slot where X may be negative. -/
def columnWidth (j : ℕ) :=
  if l.left then (j + 1) - f.t * (l.σ * (j + 1) + l.base j)
  else (j + 1) * f.D - f.t * l.base j

def columnTop (W σ' : ℝ) (j : ℕ) :=
  if l.left then l.base j + l.σ + (l.σ - σ') * j + (l.b - (l.first j : ℝ))
  else l.base j + (l.σ - σ') * l.cornerX W j + (f.t + σ') * f.C +
    (l.b - (l.first j : ℝ)) * f.C * (1 - f.t * σ')

variable {W σ' : ℝ} {j k : ℕ} {z : Point}

theorem column_edges (wide : l.columnWidth j ≤ W) (h : z ∈ (l.column W j k).openTile) :
    0 < z.1 ∧ f.X z < W := by
  have above := l.column_above h
  unfold Y at above
  unfold columnWidth at wide
  cases side : l.left
  · simp only [side, Bool.false_eq_true, ite_false] at wide
    obtain ⟨u,v,hu,hU,_,_,hx,_,_⟩ := l.sloping_coords side h
    have dp := zero_lt_one.trans_le f.Dlo
    have lower := mul_lt_mul_of_pos_right hU dp
    have upper := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hu) dp
    refine ⟨pos_of_mul_pos_right ?_ l.det_pos.le, by linarith only [upper, hx]⟩
    unfold Frame.X at hx
    linarith only [wide, hx, lower, mul_lt_mul_of_pos_left above f.ht]
  · rw [ite_eq_left side] at wide
    obtain ⟨u,v,hu,hU,hv,_,hx,hy⟩ := l.upright_coords side h
    unfold Frame.X
    rw [hx,hy]
    exact ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hu,
      by linarith only [wide, hU,
        mul_pos f.ht (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hv)]⟩

theorem column_below (lo : 0 ≤ σ') (det : 0 < 1 - f.t * σ')
    (idx : l.first j + k < l.b) (h : z ∈ (l.column W j k).openTile) :
    z.2 - σ' * z.1 < l.columnTop W σ' j := by
  have count : (l.first j : ℝ) + k + 1 ≤ l.b := by exact_mod_cast idx
  unfold columnTop
  cases side : l.left
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨u,v,_,hU,_,hV,_,hx,hy⟩ := l.sloping_coords side h
    have len : k + v < (l.b : ℝ) - l.first j := by linarith only [hV,count]
    have a := mul_lt_mul_of_pos_right hU (mul_pos (add_pos_of_pos_of_nonneg f.ht lo) f.Cp)
    have b := mul_lt_mul_of_pos_right len (mul_pos f.Cp det)
    rw [hx,hy,cornerY]
    linarith only [a,b]
  · rw [ite_eq_left rfl]
    obtain ⟨u,v,hu,_,_,hV,hx,hy⟩ := l.upright_coords side h
    rw [hx,hy]
    linarith only [count, hV, mul_nonneg lo hu.le]

end Layer

end SquarePacking.WastedSpace.FourAngles
