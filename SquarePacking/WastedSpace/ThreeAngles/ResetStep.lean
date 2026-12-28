module

public import SquarePacking.WastedSpace.ThreeAngles.ResetPacking
public import SquarePacking.WastedSpace.ThreeAngles.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer with a two-thirds vertical correction -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (xi budget remaining)

open FourAngles (Profile resetWidth xi_pos)

def Above (F : Layout) (W H : ℝ) (g : Profile F.pos) (v loss : ℝ) :=
  Fits (angles F : Set ℝ) (remaining F.neg.t W H g.F)
    (budget F.pos.m F.neg.t F.pos.s W H (2 / 3 * v) - loss)

namespace Reset

variable {F : Layout} (l : Reset F)

def rise := (l.b : ℝ) + 2/3*l.u.u 0 + (40*F.pos.p + F.pos.s)

theorem rise_gap : l.rise - l.b ∈ Icc (0 : ℝ) 2 := by
  unfold rise
  constructor <;> linarith [(l.u.range 0).1,(l.u.range 0).2,F.pos.shi,
    F.pos.pp,F.pos.sp,F.pos.psmall]

theorem advance {H q : ℝ} {g : Profile F.pos}
    (change : ∀ x, g.V x = l.g.V x - 2 / 3 * l.u.u x + 2 / 3 * l.u.u 0)
    (height : 4 * F.pos.m ≤ H)
    (tail : Fits (angles F : Set ℝ)
      (remaining F.neg.t (l.W - 1 + F.neg.t * l.rise) (H - l.rise) g.F) q) :
    Fits (angles F : Set ℝ) (remaining F.neg.t l.W H l.g.F)
      (F.pos.m * (l.b : ℝ) + (H - l.rise - 1) + q) := by
  let M := (l.b : ℝ) + 40*F.pos.p + 2/3*l.u.u 0
  have d : l.rise = M + F.pos.s := by unfold M rise; ring
  have b := l.size.1
  refine FourAngles.advance (G := fun x => M + F.pos.s*x - g.V x) (by simp [angles]) F.neg.ht
    (by linarith [(l.width_range).1,F.pos.mlarge]) (by linarith [l.rise_gap.1,F.pos.mlarge])
    (by linarith [l.rise_gap.2,l.size.2,F.pos.mlarge]) ?_ ?_ ?_ ?_ tail
  · intro x _
    left
    unfold Profile.F M
    linarith only [change x,(l.u.range x).1,F.pos.pp,Nat.cast_nonneg (α := ℝ) l.b]
  · intro x hx
    have a := g.mono hx.1.le
    rw [g.zero] at a
    linarith only [a,d,mul_le_of_le_one_right F.pos.sp.le hx.2.le]
  · intro x _
    unfold Profile.F
    linarith only [d,g.mono (show x ≤ 1+x by linarith)]
  · apply l.fits.mono _ le_rfl
    intro z hz
    have low := l.low hz
    obtain ⟨xp,e,bot,top⟩ := hz
    unfold Profile.Y Profile.F at bot top
    refine ⟨⟨xp,e,sub_pos.mp bot,low.trans_le height⟩,?_⟩
    unfold M
    linarith only [top,change z.1]


theorem cost {H v : ℝ} (out : l.W - 1 + F.neg.t * l.rise ∈
    Icc ((F.pos.m : ℝ) - 1 - xi F.pos) (F.pos.m - 1 + 11 * xi F.pos)) (high : l.rise ≤ F.pos.m) :
    budget F.pos.m F.neg.t F.pos.s l.W H (2/3*v) -
      budget F.pos.m F.neg.t F.pos.s (l.W-1+F.neg.t*l.rise)
        (H-l.rise) (2/3*(v+2*l.u.u 0-1)) -
      (F.pos.m * (l.b : ℝ) + (H-l.rise-1)) ≤ 32*F.pos.m*xi F.pos := by
  have w := l.wide.2
  unfold resetWidth at w
  have a : l.W - (F.pos.m-1 : ℝ) ≤ 11*xi F.pos := by
    linarith only [w,F.scale.px,F.tp,F.pos.pp]
  have lo : 0 ≤ l.rise := by linarith [l.rise_gap.1,l.size.1,F.pos.mlarge]
  have b : |l.rise - 2/3*F.pos.m| ≤ (F.pos.m : ℝ) := by rw [abs_le]; constructor <;> linarith
  have t : F.neg.t * |l.rise - 2/3*F.pos.m| ≤ 12*xi F.pos := by
    rw [← abs_of_pos F.neg.ht,← abs_mul,abs_le]
    constructor <;> linarith only [a,F.tm,out.1,out.2,l.width_range.1,xi_pos F.pos]
  have quad := mul_le_mul t b (abs_nonneg _) (by linarith [xi_pos F.pos])
  rw [mul_assoc,← sq,sq_abs] at quad
  have x := mul_le_mul a high lo (by linarith [xi_pos F.pos])
  have y := mul_le_mul_of_nonneg_left
    (show 40*F.pos.p + F.pos.s ≤ xi F.pos by linarith [F.pos.shi,F.scale.px,F.pos.pp])
    (Nat.cast_nonneg (α := ℝ) F.pos.m)
  rw [ThreeAngles.step]
  linarith only [x,y,quad,F.scale.mass,congrArg (fun z : ℝ => z*F.pos.m)
    (show l.rise = (l.b : ℝ) + 2/3*l.u.u 0 + (40*F.pos.p+F.pos.s) from rfl)]

end Reset

variable {F : Layout} {W H : ℝ}

theorem reset_layer (g G : Profile F.pos) (u : Pulse F)
    (change : ∀ x, G.V x = g.V x - 2 / 3 * u.u x + 2 / 3 * u.u 0)
    (v v' T : ℝ) (marker : v' = v + 2 * u.u 0 - 1)
    (dest : T ∈ Icc ((F.pos.m : ℝ) - 1 - xi F.pos) (resetWidth F.pos))
    (w : W ∈ band F (resetWidth F.pos)) (height : 4 * F.pos.m ≤ H) :
    ∃ d ∈ Icc 0 (F.pos.m : ℝ), ∃ B ∈ band F T, ∀ cost,
      Above F B (H-d) G v' cost →
      Above F W H g v (32*F.pos.m*xi F.pos + cost) := by
  have a := dest.1
  have b := dest.2
  have c := w.1
  have e := w.2
  unfold resetWidth at b c e
  have r : 1+T-W ∈ Icc (3/4 : ℝ) (5/4) := by
    constructor <;> linarith only [a,b,c,e,F.scale.xs,F.small]
  let n := ⌈(1+T-W) / F.neg.t⌉₊
  have lo : 1+T-W ≤ n*F.neg.t := (div_le_iff₀ F.neg.ht).mp (Nat.le_ceil _)
  have hi : ((n : ℝ)-1)*F.neg.t < 1+T-W := (lt_div_iff₀ F.neg.ht).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg (by linarith [r.1]) F.neg.ht.le)))
  have size : (n : ℝ) ∈ Icc ((F.pos.m : ℝ)/2) (9/10*F.pos.m) := by
    constructor <;> apply le_of_mul_le_mul_left _ F.neg.ht <;>
      linarith only [lo,hi,F.tm,F.small,r.1,r.2]
  let l : Reset F := ⟨g,u,W,n,w,size.1,by linarith [size.2,F.pos.mlarge]⟩
  have gap : l.rise - n ∈ Icc 0 (2 : ℝ) := l.rise_gap
  have out : W-1+F.neg.t*l.rise ∈ band F T := by
    constructor <;> linarith only [lo,hi,F.neg.ht,
      mul_nonneg F.neg.ht.le gap.1,mul_le_mul_of_nonneg_left gap.2 F.neg.ht.le]
  have high : l.rise ≤ F.pos.m := by linarith [gap.2,size.2,F.pos.mlarge]
  refine ⟨l.rise,⟨by linarith [gap.1,size.1,F.pos.mlarge],high⟩,_,out,?_⟩
  intro loss tail
  subst v'
  have bounds : W-1+F.neg.t*l.rise ∈ Icc ((F.pos.m : ℝ)-1-xi F.pos)
      (F.pos.m-1+11*xi F.pos) :=
    ⟨a.trans out.1,by linarith only [out.2,b,F.scale.px,F.tp,F.neg.ht]⟩
  have s := l.cost (v := v) (H := H) bounds high
  unfold Above at *
  apply (l.advance change height tail).lower
  change budget F.pos.m F.neg.t F.pos.s W H (2/3*v) - _ ≤ F.pos.m * (n : ℝ) + _ + _
  change budget F.pos.m F.neg.t F.pos.s W H (2/3*v) -
    budget F.pos.m F.neg.t F.pos.s (W-1+F.neg.t*l.rise) (H-l.rise) (2/3*(v+2*u.u 0-1)) -
    (F.pos.m * (n : ℝ) + (H-l.rise-1)) ≤ _ at s
  linarith only [s]

end SquarePacking.WastedSpace.ThreeAngles
