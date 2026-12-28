module

public import SquarePacking.WastedSpace.FourAngles.Cycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Upright columns above the last incomplete run -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H v : ℝ}

theorem final_strip (h : Scale f) (w : W ∈ window f (slack f.t) v)
    (hv : v ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ H) (short : H ≤ 5 * f.m) :
    Fills f W H v (30 * f.m) := by
  let s := f.s - f.t*v
  have b : s ∈ Icc 0 f.s := (Layer.slopes (show v ∈ Icc (0 : ℝ) 2 by
    exact ⟨hv.1,by linarith [hv.2]⟩)).1
  have a := w.1
  have c := w.2
  unfold target at a c
  have lo : (f.m : ℝ) - 1 ≤ W := by
    linarith only [a,mul_nonneg f.pnn hv.1,(slack_bounds f.ht h.slope).1,f.ht]
  have hi : W ≤ f.m := by
    linarith only [c,mul_le_of_le_one_right f.pnn hv.2,(slack_bounds f.ht h.slope).2,
      f.psmall,f.small]
  have r := stack_sum f (remaining f.t W H (s * ·)) 0 (H-1-s) (-s) (f.m-2)
  unfold Fills
  apply Fits.lower (r _)
  · rw [msub]
    have e : budget f.m f.t f.s W H v = W*H + f.t*H^2/2 - s*(f.m : ℝ)^2/2 := by
      unfold budget s
      linear_combination -(v*f.m/2)*h.tm
    rw [e]
    have t : f.t*H ≤ 5 := by linarith only [mul_le_mul_of_nonneg_left short f.ht.le,h.tm]
    linarith only [mul_le_mul_of_nonneg_right hi hp, mul_le_mul_of_nonneg_right t hp,
      short,f.mlarge,mul_nonneg b.1 (Nat.cast_nonneg (α := ℝ) f.m),
      show s ≤ 1 by linarith [b.2,f.shi,f.psmall]]
  · intro i hi'
    have i' : (i : ℝ) < f.m - 2 := by rw [← msub]; exact_mod_cast hi'
    rw [zero_add]
    apply rounded_stack f i (s*(i+1))
    intro z x X y Y
    have yp := (mul_nonneg b.1 (show 0 ≤ (i : ℝ)+1 by positivity)).trans_lt y
    exact ⟨(Nat.cast_nonneg _).trans_lt x,by linarith [mul_pos f.ht yp],
      (mul_le_mul_of_nonneg_left X.le b.1).trans_lt y,by linarith only [Y]⟩

theorem finish_run (h : Scale f) (w : W ∈ band f (startWidth f)) (hp : 0 ≤ H)
    (short : H ≤ 20 * (firstReset f : ℝ) * f.m) : Fills f W H 0 (31 * f.m) := by
  obtain ⟨n,_,d,r,g,x,c⟩ := last_run h.tm h.small w hp short
  have t := final_strip h r.width ⟨drift_nonneg f n, by linarith [h.tiny]⟩ g.1 g.2.le
  exact (r.extend H _ le_rfl t).weaken (by
    linarith only [c,mul_le_mul_of_nonneg_right h.tiny (Nat.cast_nonneg (α := ℝ) f.m),f.mlarge])

theorem repeated_wall (h : Scale f) (w : W ∈ band f (startWidth f)) (hp : 0 ≤ H) :
    Fills f W H 0 (rate f * H + 31 * f.m) := by
  obtain ⟨n,hn⟩ := exists_nat_gt H
  have ht : H ≤ n * (f.m : ℝ) :=
    hn.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [f.mlarge]))
  clear hn
  induction n generalizing W H with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at ht
    exact (finish_run h w hp (ht.trans (by positivity))).weaken
      (by linarith [mul_nonneg (rate_pos f).le hp])
  | succ n ih =>
    rcases le_total H (20*(firstReset f : ℝ)*f.m) with short | tall
    · exact (finish_run h w hp short).weaken (by linarith [mul_nonneg (rate_pos f).le hp])
    obtain ⟨d,hd,B,b,run⟩ := cycle h w tall
    rw [Nat.cast_succ] at ht
    have next := ih b (sub_nonneg.mpr hd.2) (by linarith [hd.1])
    exact (run _ next).weaken (by linarith)

end SquarePacking.WastedSpace.FourAngles
