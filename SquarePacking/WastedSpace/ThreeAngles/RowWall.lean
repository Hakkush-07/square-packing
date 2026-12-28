module

public import SquarePacking.WastedSpace.ThreeAngles.ResetRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Reserving slots at the right boundary of a reset row -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (xi)

open FourAngles (Profile resetWidth xi_pos)

namespace Reset

variable {F : Layout} (l : Reset F)


theorem row_Y {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    i*l.pitch < l.g.Y z ∧ l.g.Y z < (i+1)*l.pitch + 2*F.pos.p := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.coords a
  have e : l.g.Y z = i*l.pitch + v*F.pos.a + (l.g.V z.1 - l.g.V (l.X₀ i j)) := by
    unfold Profile.Y
    rw [y]
    unfold Profile.F
    linear_combination -F.pos.s*x - u*F.pos.cs + v*F.pos.slope
  have hi : l.X₀ i j - z.1 < v*F.pos.p := by linarith only [x,mul_pos hu F.pos.cpos]
  have lo : z.1 - l.X₀ i j ≤ 1 := by
    linarith only [x,mul_lt_mul_of_pos_right hU F.pos.cpos,mul_pos hv F.pos.pp,F.pos.cle]
  have b : F.pos.a ≤ l.pitch := by
    unfold pitch
    linarith only [mul_pos F.pos.ht F.pos.pp]
  rcases le_total (l.X₀ i j) z.1 with g | g
  · constructor <;> linarith only [e,(l.g.diff g).1,(l.g.diff g).2,b,
      mul_le_mul_of_nonneg_left lo F.pos.pnn,F.pos.pp,mul_pos hv F.pos.ap,
        mul_lt_mul_of_pos_right hV F.pos.ap]
  · have q : F.pos.p^2 ≤ F.pos.a := by linarith [FourAngles.Layer.p_sq F.pos,F.pos.alo,F.pos.small]
    constructor <;> linarith only [e,(l.g.diff g).1,(l.g.diff g).2,b,F.pos.pp,
      mul_lt_mul_of_pos_left hi F.pos.pp,mul_le_mul_of_nonneg_left q hv.le,
      mul_lt_mul_of_pos_right hV F.pos.ap]

theorem row_x {i j : ℕ} {z : Point} (hj : j < F.pos.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) :
    (l.u.L i : ℝ) < z.1 ∧ |z.1 - (j + 1/2)| ≤ 3 ∧
    z.1 ≤ l.u.L i + F.pos.p + F.pos.c * ((j : ℝ)+1-l.u.L i) + 4*xi F.pos := by
  obtain ⟨u,v,hu,hU,hv,hV,x,_⟩ := l.coords a
  obtain ⟨lo,hi,g⟩ := l.start_bounds hj ji
  have b := mul_lt_mul_of_pos_right hU F.pos.cpos
  have c := mul_lt_mul_of_pos_right hV F.pos.pp
  have d := mul_pos hv F.pos.pp
  have e := mul_pos hu F.pos.cpos
  refine ⟨by linarith only [lo,x,c,e],?_,by linarith only [hi,x,b,d]⟩
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (l.u.active_slot hj ji).1) F.pos.cle
  rw [abs_le]
  constructor <;> linarith only [hi,g,h,b,c,x,d,e,F.scale.xs,F.pos.cle,F.pos.psmall]

/-- q is either the first reserved slot on the right or the wall itself. -/
theorem row_X {i j q : ℕ} {z : Point} (hj : j < F.pos.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) (jq : j < q)
    (bound : (F.pos.m : ℝ) - (1 - l.u.a) * (3 / 2 * (i : ℝ)) ≤ q + 1 / 2) :
    F.neg.X z + ((F.pos.m : ℝ) - q) * F.neg.D < l.W := by
  obtain ⟨xp,_,x⟩ := l.row_x hj ji a
  have e := (l.row_Y a).1
  unfold Profile.Y at e
  have y : (i : ℝ) ≤ z.2 := by
    linarith only [e,(l.g.F_range ((Nat.cast_nonneg _).trans xp.le)).1,
      mul_le_mul_of_nonneg_left l.pitch_lo (Nat.cast_nonneg (α := ℝ) i)]
  have le : (j : ℝ)+1 ≤ q := by exact_mod_cast jq
  have last := mul_le_mul_of_nonneg_left le F.pos.cpos.le
  have width := l.wide.1
  unfold resetWidth at width
  have slot : (F.pos.m : ℝ) - 1 ≤ q - (l.u.L i : ℝ) + 3/2*i := by
    linarith only [bound,(l.u.L_range i).2]
  unfold Frame.X
  unfold Frame.c at x last
  linarith only [x,last,width,F.scale.px,F.pos.pp,F.pos.t_le,F.scale.tm,
    mul_le_mul_of_nonneg_left slot F.pos.ht.le,mul_le_mul_of_nonneg_left y F.neg.ht.le,
    congrArg (fun t => t*(i : ℝ)) F.ratio,F.ratio,
    F.mtt,mul_le_mul_of_nonneg_left F.neg.Dhi (Nat.cast_nonneg (α := ℝ) F.pos.m),
    mul_le_mul_of_nonneg_left F.neg.Dlo (Nat.cast_nonneg (α := ℝ) q)]

end Reset

end SquarePacking.WastedSpace.ThreeAngles
