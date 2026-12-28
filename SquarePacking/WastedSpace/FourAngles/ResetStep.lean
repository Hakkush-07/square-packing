module

public import SquarePacking.WastedSpace.FourAngles.ResetPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The reset step and its cost on translating the origin -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def Above (f : Frame) (W H : ℝ) (g : Profile f) (v loss : ℝ) :=
  Fits (angles f : Set ℝ) (remaining f.t W H g.F) (budget f.m f.t f.s W H v - loss)

namespace Reset

variable {f : Frame} (l : Reset f)

def rise := (l.b : ℝ) + l.u.u 0 + (40*f.p + f.s)

theorem rise_gap : l.rise - l.b ∈ Icc (0 : ℝ) 2 := by
  unfold rise
  constructor <;> linarith [(l.u.range 0).1,(l.u.range 0).2,f.shi,f.pp,f.sp,f.psmall]

theorem advance {H q : ℝ} {g : Profile f}
    (change : ∀ x, g.V x = l.g.V x - l.u.u x + l.u.u 0)
    (height : 4 * f.m ≤ H)
    (tail : Fits (angles f : Set ℝ)
      (remaining f.t (l.W - 1 + f.t * l.rise) (H - l.rise) g.F) q) :
    Fits (angles f : Set ℝ) (remaining f.t l.W H l.g.F)
      (f.m * (l.b : ℝ) + (H - l.rise - 1) + q) := by
  let M := (l.b : ℝ) + 40*f.p + l.u.u 0
  have d : l.rise = M + f.s := by unfold M rise; ring
  have b := l.size.1
  refine FourAngles.advance (G := fun x => M + f.s*x - g.V x) (by simp [angles]) f.ht
    (by linarith [(l.h.wide l.wide).1,f.mlarge]) (by linarith [l.rise_gap.1,f.mlarge])
    (by linarith [l.rise_gap.2,l.size.2,f.mlarge]) ?_ ?_ ?_ ?_ tail
  · intro x _
    left
    unfold Profile.F M
    linarith only [change x,(l.u.range x).1,f.pp,Nat.cast_nonneg (α := ℝ) l.b]
  · intro x hx
    have a := g.mono hx.1.le
    rw [g.zero] at a
    linarith only [a,d,mul_le_of_le_one_right f.sp.le hx.2.le]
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

theorem cost {H v : ℝ} (out : l.W - 1 + f.t * l.rise ∈
    Icc ((f.m : ℝ) - 1) (f.m - 1 + 11 * xi f)) (high : l.rise ≤ 2 * f.m) :
    budget f.m f.t f.s l.W H v -
      budget f.m f.t f.s (l.W - 1 + f.t * l.rise) (H - l.rise) (v + 2 * l.u.u 0 - 1) -
      (f.m * (l.b : ℝ) + (H - l.rise - 1)) ≤ 32 * f.m * xi f := by
  have w := l.wide.2
  unfold resetWidth at w
  have a : l.W - (f.m - 1 : ℝ) ≤ 11 * xi f := by linarith [l.h.px,f.t_le,f.pp]
  have lo : 0 ≤ l.rise := by linarith [l.rise_gap.1,l.size.1,f.mlarge]
  have abs : |l.rise - f.m| ≤ (f.m : ℝ) := by rw [abs_le]; constructor <;> linarith
  have t : f.t * |l.rise - f.m| ≤ 11 * xi f := by
    rw [← abs_of_pos f.ht, ← abs_mul,abs_le]
    constructor <;> linarith only [a,l.h.tm,out.1,out.2,(l.h.wide l.wide).1]
  have quad := mul_le_mul t abs (abs_nonneg _) (by linarith [xi_pos f])
  rw [mul_assoc,← sq, sq_abs] at quad
  have x := mul_le_mul a high lo (by linarith [xi_pos f])
  have y := mul_le_mul_of_nonneg_left
    (show 40*f.p+f.s ≤ xi f by linarith [f.shi,l.h.px,f.pp]) (Nat.cast_nonneg (α := ℝ) f.m)
  have e := reset_step f.m f.t f.s l.W H v l.b l.rise (l.u.u 0) (40*f.p+f.s) l.h.tm rfl
  linarith only [x,y,quad,e,l.h.mass]

end Reset

end SquarePacking.WastedSpace.FourAngles
