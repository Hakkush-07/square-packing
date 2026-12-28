module

public import SquarePacking.WastedSpace.ThreeAngles.RowWall
public import SquarePacking.WastedSpace.ThreeAngles.ResetColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vertical clearance and enumeration of all reset tiles -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

open FourAngles (Profile resetWidth xi_pos)

namespace Reset

variable {F : Layout} (l : Reset F)


variable {i j k : ℕ} {z : Point}

theorem row_col {r : ℕ} (hj : j < F.pos.m) (hr : r < F.pos.m) (ji : i < l.u.I j)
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
    linarith only [u,v,g,F.pos.shi,F.pos.pp,
      mul_le_mul_of_nonneg_right c (zero_le_one.trans l.pitch_lo)]
  · by_cases s : l.u.left r
    · obtain ⟨p,_,_,hP,_,_,x,_⟩ := l.upright s b
      linarith only [x,hP,(l.u.inactive hr h).1 s,(l.row_x hj ji a).1]
    · have g := (l.u.inactive hr h).2 s
      have d : (j : ℝ) < r := by linarith only [g,(l.u.active_slot hj ji).2]
      have r' := l.row_X hj ji a (show j < r by exact_mod_cast d) g
      linarith only [r',(l.col_X s hr b).1]

theorem excess (j : ℕ) {x : ℝ} (e : |x - (j + 1 / 2)| ≤ 5) :
    l.u.I j * (l.pitch - 1) ≤ 2/3*l.u.u x + 17*F.pos.p := by
  have p : F.pos.t * l.u.I j ≤ 1 := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast l.u.I_le j) F.pos.ht.le).trans_eq F.scale.tm
  have u : l.u.u (j+1/2) ≤ l.u.u x + 5*F.pos.p := by
    rcases le_total x (j+1/2) with h | h
    · linarith only [(abs_le.mp (l.u.lip h)).2,
        mul_le_mul_of_nonneg_left (abs_le.mp e).1 F.pos.pnn]
    · linarith only [(abs_le.mp (l.u.lip h)).1,
        mul_le_mul_of_nonneg_left (abs_le.mp e).2 F.pos.pnn]
  linarith only [u,(l.u.I_range j).2,F.tp,F.ratio,F.neg.ht,
    congrArg (fun t => t*(l.u.I j : ℝ)) F.ratio,mul_le_mul_of_nonneg_right p F.pos.pnn,
    mul_le_mul_of_nonneg_left l.pitch_hi (Nat.cast_nonneg (α := ℝ) (l.u.I j))]

def region := {z : Point | 0 < z.1 ∧ F.neg.X z < l.W ∧ 0 < l.g.Y z ∧
  l.g.Y z < l.b + 40*F.pos.p + 2/3*l.u.u z.1}

theorem inside_row (hi : i < l.b) (hj : j < F.pos.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) : z ∈ l.region := by
  obtain ⟨xp,x,_⟩ := l.row_x hj ji a
  obtain ⟨lo,up⟩ := l.row_Y a
  have g := l.row_X hj ji a hj (by
    linarith only [mul_nonneg (sub_nonneg.mpr
      (show l.u.a ≤ 1 by linarith [l.u.limits.2,F.pos.ht])) (Nat.cast_nonneg (α := ℝ) i)])
  have b : (i : ℝ)+1 ≤ l.b := by exact_mod_cast hi
  have c : (i : ℝ)+1 ≤ l.u.I j := by exact_mod_cast ji
  exact ⟨(Nat.cast_nonneg _).trans_lt xp,by simpa using g,
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans l.pitch_lo)).trans_lt lo,
    by linarith only [b,up,F.pos.pp,l.excess j (x.trans (by norm_num)),
      mul_le_mul_of_nonneg_right c (sub_nonneg.mpr l.pitch_lo)]⟩

theorem inside_col (hj : j < F.pos.m) (hk : l.u.I j + k < l.b)
    (a : z ∈ (l.col j k).openTile) : z ∈ l.region := by
  obtain ⟨xp,edge,x⟩ := l.col_edges hj hk a
  obtain ⟨h,g⟩ := l.col_y hk a
  unfold foot at h g
  obtain ⟨p,q⟩ := abs_le.mp x
  refine ⟨xp,edge,?_,?_⟩ <;> unfold Profile.Y
  · linarith only [l.g.F_near (by linarith only [q] : z.1 ≤ (j : ℝ)+6) (by norm_num),
      h,F.pos.shi,F.pos.pp,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (l.u.I j)) (zero_le_one.trans l.pitch_lo)]
  · linarith only [l.g.F_near (by linarith only [p] : (j : ℝ) ≤ z.1+5) (by norm_num),
      l.excess j x,g,F.pos.shi,F.pos.pp,F.tp]

end Reset

namespace Reset

variable {F : Layout} (l : Reset F)


def tile (i j : ℕ) :=
  if i < l.u.I j then l.row i j else l.col j (i - l.u.I j)

theorem fits : Fits (angles F : Set ℝ) l.region (F.pos.m * (l.b : ℝ)) := by
  apply Fits.of_family (fun a : Fin l.b × Fin F.pos.m => l.tile a.1 a.2)
  · simp [mul_comm]
  · intro a
    unfold tile
    split
    · simp [row,tileAt,angles]
    · unfold col
      split <;> simp [tileAt,angles]
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ z a
    change z ∈ (l.tile i j).openTile at a
    unfold tile at a
    split at a
    · exact l.inside_row hi hj ‹_› a
    · exact l.inside_col hj (by omega) a
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨k,hk⟩,⟨r,hr⟩⟩ z a b
    change z ∈ (l.tile i j).openTile at a
    change z ∈ (l.tile k r).openTile at b
    suffices i = k ∧ j = r from Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    unfold tile at a b
    split at a <;> split at b
    · exact l.row_unique hj hr ‹_› ‹_› a b
    · exact (l.row_col hj hr ‹_› (by omega) a b).elim
    · exact (l.row_col hr hj ‹_› (by omega) b a).elim
    · obtain ⟨e,g⟩ := l.col_unique hj hr (by omega) (by omega) a b
      subst r
      exact ⟨by omega,rfl⟩

theorem low {z : Point} (a : z ∈ l.region) : z.2 < 4*F.pos.m := by
  obtain ⟨xp,edge,_,top⟩ := a
  unfold Profile.Y at top
  unfold Frame.X at edge
  by_contra! hi
  have yp : 0 ≤ z.2 := by linarith [F.pos.mlarge]
  linarith only [xp,hi,top,edge,l.width_range.2,(l.g.F_range xp.le).2,
    (l.u.range z.1).2, l.size.2,F.pos.mlarge,F.pos.psmall,mul_le_mul_of_nonneg_right F.neg.small yp,
    mul_le_mul_of_nonneg_right (show F.pos.s ≤ 1/8 by linarith [F.pos.shi,F.pos.psmall]) xp.le]

end Reset

end SquarePacking.WastedSpace.ThreeAngles
