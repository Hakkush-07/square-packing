module

public import SquarePacking.WastedSpace.FourAngles.CapCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Returning to the original cut by adding upright columns -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H v : ℝ}

theorem cap_line (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    {i : ℕ} (hi : i < capSlots f) :
    let x := (f.m : ℝ) - 2 - capSlots f + i
    (evenCut h hv (le_refl (repeats f))).F (x+1) + (intercept f + steep f*i) + 1 ≤ f.s*x := by
  intro x
  have a : 0 ≤ x := by unfold x; linarith [cap_fits f,Nat.cast_nonneg (α := ℝ) i]
  have b : x + 1 ≤ f.m := by
    unfold x
    linarith [show (i : ℝ) < capSlots f by exact_mod_cast hi]
  have c : f.t * (x+1) ≤ 1 := (mul_le_mul_of_nonneg_left b f.ht.le).trans_eq h.tm
  have e := clip_eq f (by linarith : 0 ≤ x+1) c
  have u : tent f (x+1) ≤ down f * (1 - f.t*(x+1)) := by
    rw [tent,e]
    exact min_le_right ..
  have g : 1 - f.t*(x+1) = f.t * (capSlots f + 1 - (i : ℝ)) := by
    unfold x
    linarith only [h.tm]
  change f.s*(x+1) - shape f v (repeats f) 0 (x+1) + _ + _ ≤ _
  unfold shape intercept steep
  rw [e]
  have z := mul_nonneg ((eta_pos f).le.trans hv.1)
    (mul_nonneg f.ht.le (show 0 ≤ x+1 by linarith))
  linarith only [z, f.shi, f.psmall,mul_le_mul_of_nonneg_left u (N_pos f).le,
    congrArg (fun y => y * (repeats f : ℝ) * (1 + down f)) g]

theorem close_cap (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    (vhi : v ≤ eta f + 5 * f.p) (w : W ∈ band f (startWidth f))
    (height : (f.m : ℝ) ≤ H) {cost : ℝ} (tail : Fills f W H 0 cost) :
    Above f W H (evenCut h hv (le_refl (repeats f))) v (10 * f.m * eta f ^ 2 + cost) := by
  let g := evenCut h hv (le_refl (repeats f))
  let R := remaining f.t W H g.F
  let U := {z : Point | z ∈ R ∧ z.2 < f.s*z.1}
  have bottom := stack_sum f U ((f.m : ℝ)-2-capSlots f) (intercept f) (steep f)
    (capSlots f)
  have fill : Fits (angles f : Set ℝ) U (f.m*v/2 - 10*f.m*eta f^2) := by
    apply Fits.lower (bottom _) (cap_count f h vhi)
    intro i hi
    let x := (f.m : ℝ) - 2 - capSlots f + i
    apply rounded_stack f x (g.F (x+1))
    intro z a b c d
    have e : 0 ≤ x := by unfold x; linarith [cap_fits f,Nat.cast_nonneg (α := ℝ) i]
    have k : x+1 ≤ (f.m : ℝ)-2 := by
      have r : (i : ℝ)+1 ≤ capSlots f := by exact_mod_cast hi
      unfold x
      linarith
    have y := (g.F_range (by linarith : 0 ≤ x+1)).1.trans_lt c
    have top : z.2 < f.s*x := d.trans_le (cap_line h hv hi)
    have small : f.s*x ≤ x := mul_le_of_le_one_left e (by linarith [f.shi,f.psmall])
    exact ⟨⟨e.trans_lt a,by linarith [h.start.1,w.1,mul_pos f.ht y],
      (g.bounds b.le).1.trans_lt c, by linarith⟩,top.trans (mul_lt_mul_of_pos_left a f.sp)⟩
  have sub : ∀ z ∈ remaining f.t W H ((f.s - f.t*0) * ·), z ∈ R := by
    rintro z ⟨a,b,c,d⟩
    simp only [mul_zero, sub_zero] at c
    exact ⟨a,b,(g.F_range a.le).2.trans_lt c,d⟩
  unfold Above
  unfold Fills at tail
  have t := fill.add (T := R) tail (fun _ hz => hz.1) sub (by
    rintro z a ⟨_,_,b,_⟩
    simp only [mul_zero,sub_zero] at b
    exact b.not_ge a.2.le)
  exact t.lower (by linarith only [cap f.m f.t f.s W H v])

end SquarePacking.WastedSpace.FourAngles
