module

public import SquarePacking.WastedSpace.FourAngles.RowWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Upright and sloping columns with a common starting height -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


def foot (j : ℕ) := l.g.F j + l.u.I j * l.pitch + 12*f.p
def right (j : ℕ) := l.W - ((f.m : ℝ)-1-j)*f.D + f.t * l.foot j

open Classical in
def col (j k : ℕ) :=
  if l.u.left j then tileAt 0 j (l.foot j + k)
  else tileAt f.β (l.right j - f.C + k*f.t*f.C) (l.foot j + f.t*f.C + k*f.C)

variable {j k : ℕ} {z : Point}

theorem upright (s : l.u.left j) (a : z ∈ (l.col j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = j+u ∧ z.2 = l.foot j + (k+v) := by
  rw [col,ite_eq_left s] at a
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  exact ⟨u,v,hu,hU,hv,hV,by simpa using x,by simpa [add_assoc] using y⟩

theorem slant (s : ¬ l.u.left j) (a : z ∈ (l.col j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.X z = l.W - ((f.m : ℝ)-1-j+u)*f.D ∧
      z.2 = l.foot j + u*f.t*f.C + (k+v)*f.C := by
  rw [col,ite_eq_right s] at a
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  rw [f.sin_eq, show Real.cos f.β = f.C from rfl] at x y
  refine ⟨1-u,v,by linarith,by linarith,hv,hV,?_,by linarith⟩
  unfold Frame.X
  rw [x,y,right]
  linear_combination (1-u)*f.Dformula

theorem col_y (hk : l.u.I j + k < l.b) (a : z ∈ (l.col j k).openTile) :
    l.foot j < z.2 ∧ z.2 ≤ l.foot j + ((l.b : ℝ)-l.u.I j) + f.t := by
  have c : (l.u.I j : ℝ) + k + 1 ≤ l.b := by exact_mod_cast hk
  by_cases s : l.u.left j
  · obtain ⟨_,v,_,_,hv,hV,_,y⟩ := l.upright s a
    constructor <;> linarith only [hv,hV,y,c,f.ht,Nat.cast_nonneg (α := ℝ) k]
  · obtain ⟨u,v,hu,hU,hv,hV,_,y⟩ := l.slant s a
    have p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hv
    constructor <;> linarith only [y,c,hV,mul_pos p f.Cp,
      mul_pos (mul_pos hu f.ht) f.Cp,mul_le_of_le_one_right p.le f.Cle,
      mul_le_of_le_one_right (mul_pos hu f.ht).le f.Cle,mul_lt_mul_of_pos_right hU f.ht]

theorem col_X (s : ¬ l.u.left j) (hj : j < f.m) (a : z ∈ (l.col j k).openTile) :
    l.W - ((f.m : ℝ)-j)*f.D < f.X z ∧
    j - (1 : ℝ) + 10*xi f - 2*f.t < f.X z ∧ f.X z < l.W ∧ f.X z ≤ j + (1 : ℝ) := by
  obtain ⟨u,_,hu,hU,_,_,x,_⟩ := l.slant s a
  have g : (j : ℝ) + 1 ≤ f.m := by exact_mod_cast hj
  have p := zero_lt_one.trans_le f.Dlo
  have b : l.W - ((f.m : ℝ)-j)*f.D < f.X z := by
    linarith only [x,mul_lt_mul_of_pos_right hU p]
  have w := l.wide.1
  unfold resetWidth at w
  refine ⟨b,?_,?_,?_⟩
  · linarith only [w,b,f.mt2,mul_le_mul_of_nonneg_left f.Dhi (Nat.cast_nonneg (α := ℝ) f.m),
      mul_le_mul_of_nonneg_left f.Dlo (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [x,mul_pos (show 0 < (f.m : ℝ)-1-j+u by linarith) p]
  · linarith only [x,(l.h.wide l.wide).2,mul_pos hu p,
      mul_le_mul_of_nonneg_left f.Dlo (show 0 ≤ (f.m : ℝ)-1-j by linarith)]

theorem pitch_small : l.pitch ≤ 1 + 2*f.t := by
  linarith only [l.pitch_hi,mul_le_mul_of_nonneg_left f.psmall f.ht.le,f.ht]

theorem col_height (hj : j < f.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) : (l.u.I j : ℝ) < z.2 ∧ z.2 ≤ 3*f.m := by
  obtain ⟨lo,hi⟩ := l.col_y hk a
  unfold foot at lo hi
  have n := Nat.cast_nonneg (α := ℝ) j
  have g := l.g.F_range n
  have q : f.s ≤ 1/4 := by linarith [f.shi,f.psmall]
  have m : f.t * l.u.I j ≤ 1 := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast l.u.I_le l.h j) f.ht.le).trans_eq l.h.tm
  have i := Nat.cast_nonneg (α := ℝ) (l.u.I j)
  constructor <;> linarith only [lo,hi,m,l.size.2,f.mlarge,f.pp,f.small,f.psmall,
    g.1,g.2,mul_le_mul_of_nonneg_right q n,show (j : ℝ) < f.m by exact_mod_cast hj,
    mul_le_mul_of_nonneg_left l.pitch_small i,mul_le_mul_of_nonneg_left l.pitch_lo i]

end Reset

end SquarePacking.WastedSpace.FourAngles
