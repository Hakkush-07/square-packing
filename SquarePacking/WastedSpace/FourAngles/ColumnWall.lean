module

public import SquarePacking.WastedSpace.FourAngles.ResetColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Clearance across the peak and along the sloping wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


variable {j k : ℕ} {z : Point}

theorem right_x (s : ¬ l.u.left j) (hj : j < f.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) {x : ℝ}
    (xp : x ≤ l.u.a * f.m + 1 / 2) (xj : x ≤ j) : x < z.1 := by
  have g := (l.col_X s hj a).2.1
  unfold Frame.X at g
  have y := mul_lt_mul_of_pos_left (l.col_height hj hk a).1 f.ht
  have near : l.u.a * f.m ≤ j + 1/2 := by
    apply le_of_mul_le_mul_left _ f.ht
    rw [mul_left_comm,l.h.tm,mul_one]
    exact not_lt.mp s
  have d := (abs_le.mp (l.u.lip near)).1
  rw [l.u.peak_at] at d
  have dx : f.p * x ≤ f.p * (l.u.a * f.m + 1/2) := mul_le_mul_of_nonneg_left xp f.pnn
  have dx' := mul_le_mul_of_nonneg_left xj (show 0 ≤ 1 - f.p by linarith [f.psmall])
  linarith only [g,y,d,dx,dx',l.h.px,f.t_le,f.pp,(l.u.I_range j).1]

theorem left_x (s : l.u.left j) (a : z ∈ (l.col j k).openTile) :
    z.1 < l.u.a * f.m + 1/2 ∧ z.1 < (f.m : ℝ) - 1 := by
  obtain ⟨u,_,_,hU,_,_,x,_⟩ := l.upright s a
  have g : (j : ℝ)+1/2 < l.u.a * f.m := by
    apply lt_of_mul_lt_mul_left _ f.ht.le
    rw [mul_left_comm f.t l.u.a,l.h.tm,mul_one]
    exact s
  have b : (j : ℝ) + 1 < f.m := by
    linarith only [g,l.h.tm,mul_le_mul_of_nonneg_right l.u.limits.2
      (Nat.cast_nonneg (α := ℝ) f.m)]
  have e : j + 1 < f.m := by exact_mod_cast b
  have d : (j : ℝ) + 1 + 1 ≤ f.m := by exact_mod_cast e
  constructor <;> linarith only [x,g,d,hU]

theorem col_edges (hj : j < f.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) :
    0 < z.1 ∧ f.X z < l.W ∧ |z.1 - (j+1/2)| ≤ 5 := by
  obtain ⟨lo,hi⟩ := l.col_height hj hk a
  by_cases s : l.u.left j
  · obtain ⟨u,_,hu,hU,_,_,x,_⟩ := l.upright s a
    have yp := (Nat.cast_nonneg _).trans_lt lo
    unfold Frame.X
    rw [abs_le]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [x,hu,hU,Nat.cast_nonneg (α := ℝ) j,
      (l.left_x s a).2,(l.h.wide l.wide).1,mul_pos f.ht yp]
  · have p := mul_nonneg l.u.limits.1 (Nat.cast_nonneg (α := ℝ) f.m)
    obtain ⟨_,g,w,b⟩ := l.col_X s hj a
    refine ⟨l.right_x s hj hk a (by linarith) (Nat.cast_nonneg j),w,?_⟩
    unfold Frame.X at g b
    rw [abs_le]
    constructor <;> linarith only [b,g,l.h.tm,xi_pos f,f.small,
      mul_le_mul_of_nonneg_left hi f.ht.le,mul_pos f.ht ((Nat.cast_nonneg _).trans_lt lo)]

theorem across {r n : ℕ} (p : l.u.left r) (s : ¬ l.u.left j)
    (hj : j < f.m) (hk : l.u.I j + k < l.b) (a : z ∈ (l.col j k).openTile)
    (b : z ∈ (l.col r n).openTile) : False := by
  have e : r < j := by
    by_contra! g
    apply s
    unfold Pulse.left at p ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith [show (j : ℝ) ≤ r by exact_mod_cast g]) f.ht.le) p
  obtain ⟨u,_,_,hU,_,_,x,_⟩ := l.upright p b
  have d : (r : ℝ)+1 ≤ j := by exact_mod_cast e
  exact (lt_irrefl _) (l.right_x s hj hk a (l.left_x p b).1.le (by linarith))

theorem col_unique {r n : ℕ} (hj : j < f.m) (hr : r < f.m)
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
      mul_right_cancel₀ (zero_lt_one.trans_le f.Dlo).ne' (by linarith only [x,m])
    have eq := index_eq (by linarith) (by linarith) (by linarith) (by linarith) e
    subst r
    have : u = p := by linarith
    subst p
    exact ⟨rfl,index_eq hv hV hq hQ (mul_right_cancel₀ f.Cp.ne' (by linarith))⟩

end Reset

end SquarePacking.WastedSpace.FourAngles
