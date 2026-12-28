module

public import SquarePacking.WastedSpace.ThreeAngles.ResetRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Containment and separation of the two kinds of column -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (xi)

open FourAngles (Profile resetWidth xi_pos)

namespace Reset

variable {F : Layout} (l : Reset F)


def foot (j : ℕ) := l.g.F j + l.u.I j * l.pitch + 12*F.pos.p
def right (j : ℕ) := l.W - ((F.pos.m : ℝ)-1-j)*F.neg.D + F.neg.t * l.foot j

open Classical in
def col (j k : ℕ) :=
  if l.u.left j then tileAt 0 j (l.foot j + k)
  else tileAt F.neg.β (l.right j - F.neg.C + k*F.neg.t*F.neg.C)
    (l.foot j + F.neg.t*F.neg.C + k*F.neg.C)

variable {j k : ℕ} {z : Point}

theorem upright (s : l.u.left j) (a : z ∈ (l.col j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = j+u ∧ z.2 = l.foot j + (k+v) := by
  rw [col,ite_eq_left s] at a
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  exact ⟨u,v,hu,hU,hv,hV,by simpa using x,by simpa [add_assoc] using y⟩

theorem slant (s : ¬ l.u.left j) (a : z ∈ (l.col j k).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      F.neg.X z = l.W - ((F.pos.m : ℝ)-1-j+u)*F.neg.D ∧
      z.2 = l.foot j + u*F.neg.t*F.neg.C + (k+v)*F.neg.C := by
  rw [col,ite_eq_right s] at a
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  rw [F.neg.sin_eq, show Real.cos F.neg.β = F.neg.C from rfl] at x y
  refine ⟨1-u,v,by linarith,by linarith,hv,hV,?_,by linarith⟩
  unfold Frame.X
  rw [x,y,right]
  linear_combination (1-u)*F.neg.Dformula

theorem col_y (hk : l.u.I j + k < l.b) (a : z ∈ (l.col j k).openTile) :
    l.foot j < z.2 ∧ z.2 ≤ l.foot j + ((l.b : ℝ)-l.u.I j) + F.neg.t := by
  have c : (l.u.I j : ℝ) + k + 1 ≤ l.b := by exact_mod_cast hk
  by_cases s : l.u.left j
  · obtain ⟨_,v,_,_,hv,hV,_,y⟩ := l.upright s a
    constructor <;> linarith only [hv,hV,y,c,F.neg.ht,Nat.cast_nonneg (α := ℝ) k]
  · obtain ⟨u,v,hu,hU,hv,hV,_,y⟩ := l.slant s a
    have p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hv
    constructor <;> linarith only [y,c,hV,mul_pos p F.neg.Cp,
      mul_pos (mul_pos hu F.neg.ht) F.neg.Cp,mul_le_of_le_one_right p.le F.neg.Cle,
      mul_le_of_le_one_right (mul_pos hu F.neg.ht).le F.neg.Cle,mul_lt_mul_of_pos_right hU F.neg.ht]

theorem col_X (s : ¬ l.u.left j) (hj : j < F.pos.m) (a : z ∈ (l.col j k).openTile) :
    l.W - ((F.pos.m : ℝ)-j)*F.neg.D < F.neg.X z ∧
    j - (1 : ℝ) + 10 * xi F.pos - 2 * F.neg.t < F.neg.X z ∧ F.neg.X z < l.W
      ∧ F.neg.X z ≤ j + (1 : ℝ) := by
  obtain ⟨u,_,hu,hU,_,_,x,_⟩ := l.slant s a
  have g : (j : ℝ) + 1 ≤ F.pos.m := by exact_mod_cast hj
  have p := zero_lt_one.trans_le F.neg.Dlo
  have b : l.W - ((F.pos.m : ℝ)-j)*F.neg.D < F.neg.X z := by
    linarith only [x,mul_lt_mul_of_pos_right hU p]
  have w := l.wide.1
  unfold resetWidth at w
  refine ⟨b,?_,?_,?_⟩
  · linarith only [w,b,F.mtt,mul_le_mul_of_nonneg_left F.neg.Dhi (Nat.cast_nonneg (α := ℝ) F.pos.m),
      mul_le_mul_of_nonneg_left F.neg.Dlo (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [x,mul_pos (show 0 < (F.pos.m : ℝ)-1-j+u by linarith) p]
  · linarith only [x,l.width_range.2,mul_pos hu p,
      mul_le_mul_of_nonneg_left F.neg.Dlo (show 0 ≤ (F.pos.m : ℝ)-1-j by linarith)]

theorem pitch_small : l.pitch ≤ 1 + 2*F.neg.t := by
  linarith only [l.pitch_hi,F.q_le,mul_le_mul_of_nonneg_left F.pos.psmall F.pos.ht.le,F.neg.ht]

theorem col_height (hj : j < F.pos.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) : (l.u.I j : ℝ) < z.2 ∧ z.2 ≤ 3*F.pos.m := by
  obtain ⟨lo,hi⟩ := l.col_y hk a
  unfold foot at lo hi
  have n := Nat.cast_nonneg (α := ℝ) j
  have g := l.g.F_range n
  have q : F.pos.s ≤ 1/4 := by linarith [F.pos.shi,F.pos.psmall]
  have m : F.neg.t * l.u.I j ≤ 3/2 := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast l.u.I_le j) F.neg.ht.le).trans_eq F.tm
  have i := Nat.cast_nonneg (α := ℝ) (l.u.I j)
  constructor <;> linarith only [lo,hi,m,l.size.2,F.pos.mlarge,F.pos.pp,F.neg.small,F.pos.psmall,
    g.1,g.2,mul_le_mul_of_nonneg_right q n,show (j : ℝ) < F.pos.m by exact_mod_cast hj,
    mul_le_mul_of_nonneg_left l.pitch_small i,mul_le_mul_of_nonneg_left l.pitch_lo i]

end Reset

namespace Reset

variable {F : Layout} (l : Reset F)


variable {j k : ℕ} {z : Point}

theorem right_x (s : ¬ l.u.left j) (hj : j < F.pos.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) {x : ℝ}
    (xp : x ≤ l.u.a * F.pos.m + 1 / 2) (xj : x ≤ j) : x < z.1 := by
  have g := (l.col_X s hj a).2.1
  unfold Frame.X at g
  have y := mul_lt_mul_of_pos_left (l.col_height hj hk a).1 F.neg.ht
  have near : l.u.a * F.pos.m ≤ j + 1/2 := by
    apply le_of_mul_le_mul_left _ F.pos.ht
    rw [mul_left_comm,F.scale.tm,mul_one]
    exact not_lt.mp s
  have d := (abs_le.mp (l.u.lip near)).1
  rw [l.u.peak_at] at d
  have dx : F.pos.p * x ≤ F.pos.p * (l.u.a * F.pos.m + 1/2) :=
    mul_le_mul_of_nonneg_left xp F.pos.pnn
  have dx' := mul_le_mul_of_nonneg_left xj (show 0 ≤ 1 - F.pos.p by linarith [F.pos.psmall])
  linarith only [g,y,d,dx,dx',F.scale.px,F.tp,F.pos.pp,(l.u.I_range j).1]

theorem left_x (s : l.u.left j) (a : z ∈ (l.col j k).openTile) :
    z.1 < l.u.a * F.pos.m + 1/2 ∧ z.1 < (F.pos.m : ℝ) - 1 := by
  obtain ⟨u,_,_,hU,_,_,x,_⟩ := l.upright s a
  have g : (j : ℝ)+1/2 < l.u.a * F.pos.m := by
    apply lt_of_mul_lt_mul_left _ F.pos.ht.le
    rw [mul_left_comm F.pos.t l.u.a,F.scale.tm,mul_one]
    exact s
  have b : (j : ℝ) + 1 < F.pos.m := by
    linarith only [g,F.scale.tm,mul_le_mul_of_nonneg_right l.u.limits.2
      (Nat.cast_nonneg (α := ℝ) F.pos.m)]
  have e : j + 1 < F.pos.m := by exact_mod_cast b
  have d : (j : ℝ) + 1 + 1 ≤ F.pos.m := by exact_mod_cast e
  constructor <;> linarith only [x,g,d,hU]

theorem col_edges (hj : j < F.pos.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) :
    0 < z.1 ∧ F.neg.X z < l.W ∧ |z.1 - (j+1/2)| ≤ 5 := by
  obtain ⟨lo,hi⟩ := l.col_height hj hk a
  by_cases s : l.u.left j
  · obtain ⟨u,_,hu,hU,_,_,x,_⟩ := l.upright s a
    have yp := (Nat.cast_nonneg _).trans_lt lo
    unfold Frame.X
    rw [abs_le]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [x,hu,hU,Nat.cast_nonneg (α := ℝ) j,
      (l.left_x s a).2,l.width_range.1,mul_pos F.neg.ht yp]
  · have p := mul_nonneg l.u.limits.1 (Nat.cast_nonneg (α := ℝ) F.pos.m)
    obtain ⟨_,g,w,b⟩ := l.col_X s hj a
    refine ⟨l.right_x s hj hk a (by linarith) (Nat.cast_nonneg j),w,?_⟩
    unfold Frame.X at g b
    rw [abs_le]
    constructor <;> linarith only [b,g,F.tm,xi_pos F.pos,F.small,
      mul_le_mul_of_nonneg_left hi F.neg.ht.le,mul_pos F.neg.ht ((Nat.cast_nonneg _).trans_lt lo)]

theorem across {r n : ℕ} (p : l.u.left r) (s : ¬ l.u.left j)
    (hj : j < F.pos.m) (hk : l.u.I j + k < l.b) (a : z ∈ (l.col j k).openTile)
    (b : z ∈ (l.col r n).openTile) : False := by
  have e : r < j := by
    by_contra! g
    apply s
    unfold Pulse.left at p ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith [show (j : ℝ) ≤ r by exact_mod_cast g]) F.pos.ht.le) p
  obtain ⟨u,_,_,hU,_,_,x,_⟩ := l.upright p b
  have d : (r : ℝ)+1 ≤ j := by exact_mod_cast e
  exact (lt_irrefl _) (l.right_x s hj hk a (l.left_x p b).1.le (by linarith))

theorem col_unique {r n : ℕ} (hj : j < F.pos.m) (hr : r < F.pos.m)
    (hk : l.u.I j + k < l.b) (hn : l.u.I r + n < l.b)
    (a : z ∈ (l.col j k).openTile) (b : z ∈ (l.col r n).openTile) : j = r ∧ k = n := by
  by_cases s : l.u.left j <;> by_cases t : l.u.left r
  · obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.upright s a
    obtain ⟨p,q,hp,hP,hq,hQ,m,g⟩ := l.upright t b
    have e := index_eq hu hU hp hP (x.symm.trans m)
    subst r
    exact ⟨rfl,index_eq hv hV hq hQ (by linarith)⟩
  · exact (l.across s t hr hn b a).elim
  · exact (l.across t s hj hk a b).elim
  · obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.slant s a
    obtain ⟨p,q,hp,hP,hq,hQ,m,g⟩ := l.slant t b
    have e : (j : ℝ) + (1-u) = r + (1-p) :=
      mul_right_cancel₀ (zero_lt_one.trans_le F.neg.Dlo).ne' (by linarith only [x,m])
    have eq := index_eq (by linarith) (by linarith) (by linarith) (by linarith) e
    subst r
    have : u = p := by linarith
    subst p
    exact ⟨rfl,index_eq hv hV hq hQ (mul_right_cancel₀ F.neg.Cp.ne' (by linarith))⟩

end Reset

end SquarePacking.WastedSpace.ThreeAngles
