module

public import SquarePacking.WastedSpace.ThreeAngles.Cycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Finishing a wall at arbitrary height -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (budget remaining)

open FourAngles (msub)

variable {F : Layout} {W H v : ℝ}

theorem final_strip (w : W ∈ window F v) (hv : v ∈ Icc (0 : ℝ) 1)
    (hp : 0 ≤ H) (short : H ≤ 4 * F.pos.m) : Fills F W H v (30 * F.pos.m) := by
  let s := F.pos.s - F.pos.t*v
  have range : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1,by linarith [hv.2]⟩
  have b : s ∈ Icc 0 F.pos.s := (F.slopes range).1
  obtain ⟨lo,hi⟩ := window_bounds range w
  have r := FourAngles.stack_sum_for (upright F) (remaining F.neg.t W H (s * ·))
    0 (H-1-s) (-s) (F.pos.m-2)
  unfold Fills
  apply Fits.lower (r _)
  · rw [msub]
    have e : budget F.pos.m F.neg.t F.pos.s W H v =
        W*H + F.neg.t*H^2/2 - s*(F.pos.m : ℝ)^2/2 := by
      unfold budget s
      linear_combination -(v*F.pos.m/2)*F.scale.tm
    rw [e]
    have t : F.neg.t*H ≤ 6 := by
      linarith only [mul_le_mul_of_nonneg_left short F.neg.ht.le,F.tm]
    linarith only [mul_le_mul_of_nonneg_right hi hp, mul_le_mul_of_nonneg_right t hp,
      short,F.pos.mlarge,mul_nonneg b.1 (Nat.cast_nonneg (α := ℝ) F.pos.m),
      show s ≤ 1 by linarith [b.2,F.pos.shi,F.pos.psmall]]
  · intro i hi'
    have i' : (i : ℝ)+1 ≤ F.pos.m - 2 := by rw [← msub]; exact_mod_cast hi'
    rw [zero_add]
    apply FourAngles.rounded_stack_for (upright F) i (s*(i+1))
    intro z x X y Y
    have yp := (mul_nonneg b.1 (show 0 ≤ (i : ℝ)+1 by positivity)).trans_lt y
    exact ⟨(Nat.cast_nonneg _).trans_lt x,by linarith [mul_pos F.neg.ht yp],
      (mul_le_mul_of_nonneg_left X.le b.1).trans_lt y,by linarith only [Y]⟩

theorem finish_run (w : W ∈ window F 0) (hp : 0 ≤ H)
    (short : H ≤ 12 * (count F : ℝ) * F.pos.m) : Fills F W H 0 (rate F*H + 30*F.pos.m) := by
  obtain ⟨n,hn,d,B,r,stop⟩ := run w hp (16*count F) le_rfl
  have left : H-d ≤ 4*F.pos.m := by
    rcases stop with e | h
    · subst n
      have g := r.rise.1
      push_cast at g
      linarith only [g,short,hp,F.pos.mlarge]
    · exact h.le
  have a := drift_range hn
  have t := final_strip r.width ⟨a.1,by linarith only [a.2,F.scale.tiny]⟩
    (sub_nonneg.mpr r.room) left
  apply (r.extend _ t).weaken
  linarith only [mul_le_mul_of_nonneg_left r.room (pairRate_pos F).le,
    mul_le_mul_of_nonneg_right (rate_le F) hp]

theorem repeated_wall (w : W ∈ window F 0) (hp : 0 ≤ H) :
    Fills F W H 0 (rate F*H + 30*F.pos.m) := by
  obtain ⟨n,hn⟩ := exists_nat_gt H
  have ht : H ≤ n * (F.pos.m : ℝ) :=
    hn.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [F.pos.mlarge]))
  clear hn
  induction n generalizing W H with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at ht
    exact finish_run w hp (ht.trans (by positivity))
  | succ n ih =>
    rcases le_total H (12 * (count F : ℝ) * F.pos.m) with short | tall
    · exact finish_run w hp short
    obtain ⟨d,hd,B,b,cy⟩ := cycle w tall
    rw [Nat.cast_succ] at ht
    have next := ih b (sub_nonneg.mpr hd.2) (by linarith [hd.1])
    exact (cy _ next).weaken (by linarith)

end SquarePacking.WastedSpace.ThreeAngles
