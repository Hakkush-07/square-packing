module

public import SquarePacking.WastedSpace.FourAngles.ResetStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Choosing a reset height and preserving the width interval -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H : ℝ}

theorem reset_layer (h : Scale f) (g G : Profile f) (u : Pulse f)
    (change : ∀ x, G.V x = g.V x - u.u x + u.u 0)
    (v v' T : ℝ) (marker : v' = v + 2 * u.u 0 - 1)
    (target : T ∈ Icc ((f.m : ℝ) - 1) (resetWidth f))
    (w : W ∈ band f (resetWidth f)) (height : 4 * f.m ≤ H) :
    ∃ d ∈ Icc 0 (2 * (f.m : ℝ)), ∃ B ∈ band f T, ∀ cost,
      Above f B (H - d) G v' cost →
      Above f W H g v (32 * f.m * xi f + cost) := by
  have a := target.1
  have b := target.2
  have c := w.1
  have e := w.2
  unfold resetWidth at b c e
  have r : 1 + T - W ∈ Icc (3/4 : ℝ) (5/4) := by
    constructor <;> linarith only [a,b,c,e,h.xs,h.slope]
  let n := ⌈(1 + T - W) / f.t⌉₊
  have lo : 1 + T - W ≤ n * f.t := (div_le_iff₀ f.ht).mp (Nat.le_ceil _)
  have hi : ((n : ℝ) - 1)*f.t < 1+T-W := (lt_div_iff₀ f.ht).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg (by linarith [r.1]) f.ht.le)))
  have size : (n : ℝ) ∈ Icc ((f.m : ℝ)/2) (3/2 * f.m) := by
    constructor <;> apply le_of_mul_le_mul_left _ f.ht <;>
      linarith only [lo,hi,h.tm,h.slope,r.1,r.2]
  let l : Reset f := ⟨h,g,u,W,n,w,size.1,by linarith [size.2,f.mlarge]⟩
  have gap : l.rise - n ∈ Icc 0 (2 : ℝ) := l.rise_gap
  have out : W - 1 + f.t * l.rise ∈ band f T := by
    constructor <;> linarith only [lo,hi,f.ht,
      mul_nonneg f.ht.le gap.1,mul_le_mul_of_nonneg_left gap.2 f.ht.le]
  have high : l.rise ≤ 2*f.m := by linarith [gap.2,size.2,f.mlarge]
  refine ⟨l.rise,⟨by linarith [gap.1,size.1,f.mlarge],high⟩,_,out,?_⟩
  intro loss tail
  subst v'
  have bounds : W - 1 + f.t*l.rise ∈ Icc ((f.m : ℝ)-1) (f.m-1+11*xi f) :=
    ⟨a.trans out.1,by linarith [out.2,h.px,f.t_le,f.ht]⟩
  have step := l.cost (v := v) (H := H) bounds high
  unfold Above at *
  apply (l.advance change height tail).lower
  change budget f.m f.t f.s W H v - _ ≤ f.m * (n : ℝ) + _ + _
  change budget f.m f.t f.s W H v - budget f.m f.t f.s (W - 1 + f.t*l.rise)
    (H - l.rise) (v+2*u.u 0-1) - (f.m * (n : ℝ) + (H - l.rise - 1)) ≤ _ at step
  linarith only [step]

end SquarePacking.WastedSpace.FourAngles
