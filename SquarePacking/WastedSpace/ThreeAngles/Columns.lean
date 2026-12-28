module

public import SquarePacking.WastedSpace.ThreeAngles.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Vertical columns and columns parallel to the central stack -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

namespace Layer

variable {F : Layout} (l : Layer F)

def base (j : ℕ) := l.first j * l.pitch + 3 * F.neg.t

/-- Intersection of the lines X = W − jD and Y = base j. -/
def cornerX (W : ℝ) (j : ℕ) :=
  (W - j * F.neg.D + F.neg.t * l.base j) / (1 - F.neg.t * l.σ)

def cornerY (W : ℝ) (j : ℕ) := l.base j + l.σ * l.cornerX W j

def column (W : ℝ) (j k : ℕ) : UnitSquare :=
  if l.left then tileAt 0 j (l.σ * (j + 1) + l.base j + k)
  else tileAt F.neg.β (l.cornerX W j - F.neg.C + k * F.neg.t * F.neg.C)
    (l.cornerY W j + F.neg.t * F.neg.C + k * F.neg.C)

theorem corner (W : ℝ) (j : ℕ) :
    l.cornerX W j - F.neg.t * l.cornerY W j = W - j * F.neg.D := by
  have h : l.cornerX W j * (1 - F.neg.t * l.σ) = _ :=
    div_mul_cancel₀ (W - j * F.neg.D + F.neg.t * l.base j) l.det_pos.ne'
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
      F.neg.X z = W - (j + u) * F.neg.D ∧
      z.1 = l.cornerX W j - u * F.neg.C + (k + v) * F.neg.t * F.neg.C ∧
      z.2 = l.cornerY W j + u * F.neg.t * F.neg.C + (k + v) * F.neg.C := by
  simp only [column, right, Bool.false_eq_true, ite_false] at h
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile h
  rw [F.neg.sin_eq, show Real.cos F.neg.β = F.neg.C from rfl] at hx hy
  refine ⟨1-u,v,by linarith,by linarith,hv,hV,?_,by linarith,by linarith⟩
  unfold Frame.X
  rw [hx,hy]
  linear_combination l.corner W j + (1-u) * F.neg.Dformula

theorem column_unique {r s : ℕ} (a : z ∈ (l.column W j k).openTile)
    (b : z ∈ (l.column W r s).openTile) : j = r ∧ k = s := by
  cases h : l.left
  · obtain ⟨u,v,hu,hU,hv,hV,hx,_,hy⟩ := l.sloping_coords h a
    obtain ⟨p,q,hp,hP,hq,hQ,px,_,py⟩ := l.sloping_coords h b
    have e : (j : ℝ) + u = r + p :=
      mul_right_cancel₀ (zero_lt_one.trans_le F.neg.Dlo).ne' (by linarith)
    have eq := index_eq hu hU hp hP e
    subst r
    have : u = p := add_left_cancel e
    subst p
    exact ⟨rfl, index_eq hv hV hq hQ (mul_right_cancel₀ F.neg.Cp.ne' (by linarith))⟩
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
    linarith only [mul_pos (mul_pos hu F.neg.Cp) (add_pos F.neg.ht l.σp),
      mul_pos (mul_pos r F.neg.Cp) l.det_pos]
  · obtain ⟨u,v,_,hU,hv,_,hx,hy⟩ := l.upright_coords side h
    rw [hx,hy]
    linarith only [mul_lt_mul_of_pos_left hU l.σp, hv, Nat.cast_nonneg (α := ℝ) k]

end Layer

end SquarePacking.WastedSpace.ThreeAngles
