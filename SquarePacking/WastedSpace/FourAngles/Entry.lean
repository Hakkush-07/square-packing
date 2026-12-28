module

public import SquarePacking.WastedSpace.FourAngles.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The vertical transition from ordinary layers to resets -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H v : ℝ}

theorem entry_width (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    (w : W ∈ window f (slack f.t) v) :
    W ∈ Icc ((f.m : ℝ) - 1) (resetWidth f) := by
  obtain ⟨a,b⟩ := w
  unfold target at a b
  have u := slack_charge h.slope
  have t := mul_le_mul_of_nonneg_left h.tiny f.pnn
  unfold resetWidth
  constructor <;> linarith only [a,b,u,t,h.px,f.t_le,f.ht,
    mul_le_mul_of_nonneg_left hv.2 f.pnn,mul_nonneg f.pnn ((eta_pos f).le.trans hv.1),
    (slack_bounds f.ht h.slope).1]

theorem enter (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    (w : W ∈ window f (slack f.t) v) (height : 2 * f.m ≤ H) :
    ∃ d ∈ Icc 0 (f.m : ℝ), ∃ B ∈ band f (resetWidth f), ∀ cost,
      Above f B (H - d) (evenCut h hv (Nat.zero_le _)) v cost →
      Fills f W H v (40 * f.m * xi f + cost) := by
  obtain ⟨lo,hi⟩ := entry_width h hv w
  let n := ⌈(resetWidth f - W)/f.t⌉₊
  let d := (n : ℝ) + 3*f.p
  have a : resetWidth f - W ≤ n*f.t := (div_le_iff₀ f.ht).mp (Nat.le_ceil _)
  have b : ((n : ℝ)-1)*f.t < resetWidth f - W :=
    (lt_div_iff₀ f.ht).mp (sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hi) f.ht.le)))
  have p : 0 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) n,f.pp]
  have out : W + f.t*d ∈ band f (resetWidth f) := by
    unfold d
    constructor <;> linarith only [a,b,f.ht,mul_nonneg f.ht.le f.pnn,
      mul_le_mul_of_nonneg_left f.psmall f.ht.le]
  have top := (h.wide out).2
  have nd : (n : ℝ) ≤ d := by unfold d; linarith [f.pp]
  have sm : f.t*d ≤ 11*xi f := by
    have r := out.2
    unfold resetWidth at r
    linarith only [r,lo,h.px,f.t_le,f.ht]
  have dm : d ≤ f.m := by
    apply le_of_mul_le_mul_left _ f.ht
    linarith only [sm,h.xs,h.tm]
  refine ⟨d,⟨p,dm⟩,_,out,?_⟩
  intro cost tail
  let g := evenCut h hv (Nat.zero_le _)
  let s := f.s - f.t*v
  have sr : s ∈ Icc 0 f.s := (Layer.slopes
    (show v ∈ Icc (0 : ℝ) 2 from ⟨(eta_pos f).le.trans hv.1, by linarith [hv.2,h.tiny]⟩)).1
  have line (x : ℝ) (xp : 0 ≤ x) : s*x ≤ g.F x := by
    have e : clip f x ≤ f.t*x :=
      min_le_of_right_le (max_le (mul_nonneg f.ht.le xp) le_rfl)
    change (f.s - f.t*v)*x ≤ f.s*x - shape f v 0 0 x
    simp only [shape,Nat.cast_zero,add_zero,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left e ((eta_pos f).le.trans hv.1)]
  let R := remaining f.t W H (s * ·)
  let U := {z : Point | z ∈ R ∧ z.2 < d + g.F z.1}
  have cols : Fits (angles f : Set ℝ) U (((f.m : ℝ)-2)*n) := by
    have e := stack_sum f U 0 n 0 (f.m-2)
    simp only [zero_add,zero_mul,add_zero,div_eq_mul_inv,msub] at e
    apply e
    intro i hI
    have i' : (i : ℝ) < f.m - 2 := by rw [← msub]; exact_mod_cast hI
    apply stack f i (s*(i+1)) n
    intro z x X y Y
    have xp := (Nat.cast_nonneg _).trans_lt x
    have yp := (mul_nonneg sr.1 (show 0 ≤ (i : ℝ)+1 by positivity)).trans_lt y
    have e := mul_le_mul_of_nonneg_left X.le sr.1
    have u : s*((i : ℝ)+1) ≤ f.m := by
      linarith [mul_le_of_le_one_left (show 0 ≤ (i : ℝ)+1 by positivity)
        (show s ≤ 1 by linarith [sr.2,f.shi,f.psmall])]
    refine ⟨⟨xp,by linarith [mul_pos f.ht yp],e.trans_lt y,by linarith⟩,?_⟩
    unfold d
    linarith only [Y,line _ xp.le,mul_le_mul_of_nonneg_left x.le sr.1,sr.2,f.shi,f.pp]
  let T := {z : Point | z ∈ R ∧ d + g.F z.1 < z.2}
  have t : Fits (angles f : Set ℝ) T (budget f.m f.t f.s (W+f.t*d) (H-d) v - cost) := by
    unfold Above at tail
    apply tail.move 0 d
    rintro z ⟨x,X,y,Y⟩
    change g.F z.1 < z.2 at y
    simp only [T,mem_ofPred_eq,zero_add]
    exact ⟨⟨x,by linarith,by linarith [line _ x.le],by linarith⟩,by linarith⟩
  have join := cols.add (T := R) t (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ x y => x.2.not_ge y.2.le)
  have bound : d ≤ 11*f.m*xi f := by
    linarith only [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) f.m),
      congrArg (fun z => z*d) h.tm]
  have loss : W*d + f.t*d^2/2 - ((f.m : ℝ)-2)*n ≤ 40*f.m*xi f := by
    have e : d - n = 3*f.p := by unfold d; ring
    linarith only [mul_le_mul_of_nonneg_right top p,mul_nonneg f.ht.le (sq_nonneg d),
      congrArg (fun z => (f.m : ℝ)*z) e,bound,nd,
      mul_le_mul_of_nonneg_left h.px (Nat.cast_nonneg (α := ℝ) f.m),h.mass]
  unfold Fills
  apply join.lower
  linarith only [loss,entry f.m f.t f.s W H v d n]

end SquarePacking.WastedSpace.FourAngles
