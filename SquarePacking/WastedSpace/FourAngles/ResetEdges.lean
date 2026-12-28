module

public import SquarePacking.WastedSpace.FourAngles.ColumnWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Vertical clearance of every slot in the reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


variable {i j k : ℕ} {z : Point}

theorem row_col {r : ℕ} (hj : j < f.m) (hr : r < f.m) (ji : i < l.u.I j)
    (hk : l.u.I r + k < l.b)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.col r k).openTile) : False := by
  rcases lt_or_ge i (l.u.I r) with h | h
  · have e := (abs_le.mp (l.col_edges hr hk b).2.2).2
    have g := l.g.F_near (by linarith only [e] : z.1 ≤ (r : ℝ) + 6) (by norm_num)
    have c : (i : ℝ) + 1 ≤ l.u.I r := by exact_mod_cast h
    have u := (l.row_Y a).2
    have v := (l.col_y hk b).1
    unfold foot at v
    unfold Profile.Y at u
    linarith only [u,v,g,f.shi,f.pp,mul_le_mul_of_nonneg_right c (zero_le_one.trans l.pitch_lo)]
  · by_cases s : l.u.left r
    · obtain ⟨p,_,_,hP,_,_,x,_⟩ := l.upright s b
      linarith only [x,hP,(l.u.inactive l.h hr h).1 s,(l.row_x hj ji a).1]
    · have g := (l.u.inactive l.h hr h).2 s
      have d : (j : ℝ) < r := by linarith only [g,(l.u.active_slot l.h hj ji).2]
      have r' := l.row_X hj ji a (show j < r by exact_mod_cast d) g
      linarith only [r',(l.col_X s hr b).1]

theorem excess (j : ℕ) {x : ℝ} (e : |x - (j + 1 / 2)| ≤ 5) :
    l.u.I j * (l.pitch - 1) ≤ l.u.u x + 17*f.p := by
  have p : f.t * l.u.I j ≤ 1 := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast l.u.I_le l.h j) f.ht.le).trans_eq l.h.tm
  have u : l.u.u (j+1/2) ≤ l.u.u x + 5*f.p := by
    rcases le_total x (j+1/2) with h | h
    · linarith only [(abs_le.mp (l.u.lip h)).2,
        mul_le_mul_of_nonneg_left (abs_le.mp e).1 f.pnn]
    · linarith only [(abs_le.mp (l.u.lip h)).1,
        mul_le_mul_of_nonneg_left (abs_le.mp e).2 f.pnn]
  linarith only [u,(l.u.I_range j).2,f.t_le,f.ht,mul_le_mul_of_nonneg_right p f.pnn,
    mul_le_mul_of_nonneg_left l.pitch_hi (Nat.cast_nonneg (α := ℝ) (l.u.I j))]

def region := {z : Point | 0 < z.1 ∧ f.X z < l.W ∧ 0 < l.g.Y z ∧
  l.g.Y z < l.b + 40*f.p + l.u.u z.1}

theorem inside_row (hi : i < l.b) (hj : j < f.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) : z ∈ l.region := by
  obtain ⟨xp,x,_⟩ := l.row_x hj ji a
  obtain ⟨lo,up⟩ := l.row_Y a
  have g := l.row_X hj ji a hj (by
    linarith only [mul_nonneg (sub_nonneg.mpr
      (show l.u.a ≤ 1 by linarith [l.u.limits.2,f.ht])) (Nat.cast_nonneg (α := ℝ) i)])
  have b : (i : ℝ)+1 ≤ l.b := by exact_mod_cast hi
  have c : (i : ℝ)+1 ≤ l.u.I j := by exact_mod_cast ji
  exact ⟨(Nat.cast_nonneg _).trans_lt xp,by simpa using g,
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans l.pitch_lo)).trans_lt lo,
    by linarith only [b,up,f.pp,l.excess j (x.trans (by norm_num)),
      mul_le_mul_of_nonneg_right c (sub_nonneg.mpr l.pitch_lo)]⟩

theorem inside_col (hj : j < f.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) : z ∈ l.region := by
  obtain ⟨xp,edge,x⟩ := l.col_edges hj hk a
  obtain ⟨h,g⟩ := l.col_y hk a
  unfold foot at h g
  obtain ⟨p,q⟩ := abs_le.mp x
  refine ⟨xp,edge,?_,?_⟩ <;> unfold Profile.Y
  · linarith only [l.g.F_near (by linarith only [q] : z.1 ≤ (j : ℝ)+6) (by norm_num),
      h,f.shi,f.pp,mul_nonneg (Nat.cast_nonneg (α := ℝ) (l.u.I j)) (zero_le_one.trans l.pitch_lo)]
  · linarith only [l.g.F_near (by linarith only [p] : (j : ℝ) ≤ z.1+5) (by norm_num),
      l.excess j x,g,f.shi,f.pp,f.t_le]

end Reset

end SquarePacking.WastedSpace.FourAngles
