module

public import SquarePacking.WastedSpace.FourAngles.ResetRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Rows clear both walls and the bases of later stacks -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


theorem row_Y {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    i*l.pitch < l.g.Y z ∧ l.g.Y z < (i+1)*l.pitch + 2*f.p := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.coords a
  have e : l.g.Y z = i*l.pitch + v*f.a + (l.g.V z.1 - l.g.V (l.X₀ i j)) := by
    unfold Profile.Y
    rw [y]
    unfold Profile.F
    linear_combination -f.s*x - u*f.cs + v*f.slope
  have hi : l.X₀ i j - z.1 < v*f.p := by linarith only [x,mul_pos hu f.cpos]
  have lo : z.1 - l.X₀ i j ≤ 1 := by
    linarith only [x,mul_lt_mul_of_pos_right hU f.cpos,mul_pos hv f.pp,f.cle]
  have b : f.a ≤ l.pitch := by
    unfold pitch
    linarith only [mul_pos f.ht f.pp]
  rcases le_total (l.X₀ i j) z.1 with g | g
  · constructor <;> linarith only [e,(l.g.diff g).1,(l.g.diff g).2,b,
      mul_le_mul_of_nonneg_left lo f.pnn,f.pp,mul_pos hv f.ap,mul_lt_mul_of_pos_right hV f.ap]
  · have q : f.p^2 ≤ f.a := by linarith [Layer.p_sq f,f.alo,f.small]
    constructor <;> linarith only [e,(l.g.diff g).1,(l.g.diff g).2,b,f.pp,
      mul_lt_mul_of_pos_left hi f.pp,mul_le_mul_of_nonneg_left q hv.le,
      mul_lt_mul_of_pos_right hV f.ap]

theorem row_x {i j : ℕ} {z : Point} (hj : j < f.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) :
    (l.u.L i : ℝ) < z.1 ∧ |z.1 - (j + 1/2)| ≤ 3 ∧
    z.1 ≤ l.u.L i + f.p + f.c * ((j : ℝ)+1-l.u.L i) + 4*xi f := by
  obtain ⟨u,v,hu,hU,hv,hV,x,_⟩ := l.coords a
  obtain ⟨lo,hi,g⟩ := l.start_bounds hj ji
  have b := mul_lt_mul_of_pos_right hU f.cpos
  have c := mul_lt_mul_of_pos_right hV f.pp
  have d := mul_pos hv f.pp
  have e := mul_pos hu f.cpos
  refine ⟨by linarith only [lo,x,c,e],?_,by linarith only [hi,x,b,d]⟩
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (l.u.active_slot l.h hj ji).1) f.cle
  rw [abs_le]
  constructor <;> linarith only [hi,g,h,b,c,x,d,e,l.h.xs,f.cle,f.psmall]

/-- q is either the first reserved slot on the right or the wall itself. -/
theorem row_X {i j q : ℕ} {z : Point} (hj : j < f.m) (ji : i < l.u.I j)
    (a : z ∈ (l.row i j).openTile) (jq : j < q)
    (bound : (f.m : ℝ) - (1 - l.u.a) * i ≤ q + 1 / 2) :
    f.X z + ((f.m : ℝ) - q) * f.D < l.W := by
  obtain ⟨xp,_,x⟩ := l.row_x hj ji a
  have e := (l.row_Y a).1
  unfold Profile.Y at e
  have y : (i : ℝ) ≤ z.2 := by
    linarith only [e,(l.g.F_range ((Nat.cast_nonneg _).trans xp.le)).1,
      mul_le_mul_of_nonneg_left l.pitch_lo (Nat.cast_nonneg (α := ℝ) i)]
  have le : (j : ℝ)+1 ≤ q := by exact_mod_cast jq
  have last := mul_le_mul_of_nonneg_left le f.cpos.le
  have width := l.wide.1
  unfold resetWidth at width
  have slot : (f.m : ℝ) - 1 ≤ q - (l.u.L i : ℝ) + i := by
    linarith only [bound,(l.u.L_range i).2]
  unfold Frame.X
  unfold Frame.c at x last
  linarith only [x,last,width,l.h.px,f.pp,f.t_le,l.h.tm,
    mul_le_mul_of_nonneg_left slot f.ht.le,mul_le_mul_of_nonneg_left y f.ht.le,
    f.mt2,mul_le_mul_of_nonneg_left f.Dhi (Nat.cast_nonneg (α := ℝ) f.m),
    mul_le_mul_of_nonneg_left f.Dlo (Nat.cast_nonneg (α := ℝ) q)]

end Reset

end SquarePacking.WastedSpace.FourAngles
