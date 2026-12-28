module

public import SquarePacking.WastedSpace.FourAngles.Layer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The upright and sloping stacks in an ordinary layer -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

def base (j : ℕ) := l.first j * l.pitch + 3 * f.t

/-- Intersection of the lines X = W − jD and Y = base j. -/
def cornerX (W : ℝ) (j : ℕ) :=
  (W - j * f.D + f.t * l.base j) / (1 - f.t * l.σ)

def cornerY (W : ℝ) (j : ℕ) := l.base j + l.σ * l.cornerX W j

def column (W : ℝ) (j k : ℕ) : UnitSquare :=
  if l.left then tileAt 0 j (l.σ * (j + 1) + l.base j + k)
  else tileAt f.β (l.cornerX W j - f.C + k * f.t * f.C)
    (l.cornerY W j + f.t * f.C + k * f.C)

theorem corner (W : ℝ) (j : ℕ) :
    l.cornerX W j - f.t * l.cornerY W j = W - j * f.D := by
  have h : l.cornerX W j * (1 - f.t * l.σ) = _ :=
    div_mul_cancel₀ (W - j * f.D + f.t * l.base j) l.det_pos.ne'
  unfold cornerY
  linarith only [h]

variable {W : ℝ} {j k : ℕ} {z : Point}

theorem upright_coords (left : l.left = true) (h : z ∈ (l.column W j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = j + u ∧ z.2 = l.σ * (j + 1) + l.base j + (k + v) := by
  rw [column, ite_eq_left left] at h
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile h
  exact ⟨u,v,hu,hU,hv,hV,by simpa using hx,by simpa [add_assoc] using hy⟩

theorem sloping_coords (right : l.left = false) (h : z ∈ (l.column W j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.X z = W - (j + u) * f.D ∧
      z.1 = l.cornerX W j - u * f.C + (k + v) * f.t * f.C ∧
      z.2 = l.cornerY W j + u * f.t * f.C + (k + v) * f.C := by
  simp only [column, right, Bool.false_eq_true, ite_false] at h
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile h
  rw [f.sin_eq, show Real.cos f.β = f.C from rfl] at hx hy
  refine ⟨1-u,v,by linarith,by linarith,hv,hV,?_,by linarith,by linarith⟩
  unfold Frame.X
  rw [hx,hy]
  linear_combination l.corner W j + (1-u) * f.Dformula

theorem column_unique {r s : ℕ} (a : z ∈ (l.column W j k).openTile)
    (b : z ∈ (l.column W r s).openTile) : j = r ∧ k = s := by
  cases h : l.left
  · obtain ⟨u,v,hu,hU,hv,hV,hx,_,hy⟩ := l.sloping_coords h a
    obtain ⟨p,q,hp,hP,hq,hQ,px,_,py⟩ := l.sloping_coords h b
    have e : (j : ℝ) + u = r + p :=
      mul_right_cancel₀ (zero_lt_one.trans_le f.Dlo).ne' (by linarith)
    have eq := index_eq hu hU hp hP e
    subst r
    have : u = p := add_left_cancel e
    subst p
    exact ⟨rfl, index_eq hv hV hq hQ (mul_right_cancel₀ f.Cp.ne' (by linarith))⟩
  · obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := l.upright_coords h a
    obtain ⟨p,q,hp,hP,hq,hQ,px,py⟩ := l.upright_coords h b
    have eq := index_eq hu hU hp hP (hx.symm.trans px)
    subst r
    exact ⟨rfl, index_eq hv hV hq hQ (by linarith)⟩

theorem column_above (h : z ∈ (l.column W j k).openTile) : l.base j < l.Y z := by
  unfold Y
  cases side : l.left
  · obtain ⟨u,v,hu,_,hv,_,_,hx,hy⟩ := l.sloping_coords side h
    rw [hx,hy,cornerY]
    have r := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hv
    linarith only [mul_pos (mul_pos hu f.Cp) (add_pos f.ht l.σp),
      mul_pos (mul_pos r f.Cp) l.det_pos]
  · obtain ⟨u,v,_,hU,hv,_,hx,hy⟩ := l.upright_coords side h
    rw [hx,hy]
    linarith only [mul_lt_mul_of_pos_left hU l.σp, hv, Nat.cast_nonneg (α := ℝ) k]

end Layer

end SquarePacking.WastedSpace.FourAngles
