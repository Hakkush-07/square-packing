module

public import SquarePacking.WastedSpace.FourAngles.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The complete return from the switching cut to zero drift -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Scale

variable {f : Frame} (h : Scale f)
include h

theorem short_reset : (repeats f : ℝ) ≤ firstReset f := by
  apply le_of_mul_le_mul_right _ f.pp
  have a := pow_le_pow_left₀ (eta_pos f).le h.tiny 2
  have b := Np f
  unfold xi at b
  linarith only [b, (reset_scale f).1, mul_le_mul_of_nonneg_left a (eta_pos f).le,eta_pos f]

theorem reset_cost :
    40 * f.m * xi f + 64 * repeats f * f.m * xi f ≤ 170 * f.m * eta f ^ 2 := by
  have m := Nat.cast_nonneg (α := ℝ) f.m
  unfold xi
  linarith only [mul_le_mul_of_nonneg_right (N_bounds f).2 (mul_nonneg m (sq_nonneg (eta f))),
    mul_le_mul_of_nonneg_right h.tiny (mul_nonneg m (sq_nonneg (eta f))),
    mul_nonneg m (sq_nonneg (eta f))]

end Scale

theorem reset_run {f : Frame} {H W : ℝ} (h : Scale f)
    (w : W ∈ window f (slack f.t) (drift f (firstReset f)))
    (height : 10 * (firstReset f : ℝ) * f.m ≤ H) :
    ∃ d ∈ Icc 0 H, ∃ B ∈ band f (startWidth f), ∀ cost,
      Fills f B (H - d) 0 cost →
      Fills f W H (drift f (firstReset f)) (180 * f.m * eta f ^ 2 + cost) := by
  have a := mul_le_mul_of_nonneg_right h.short_reset (Nat.cast_nonneg (α := ℝ) f.m)
  have b := mul_le_mul_of_nonneg_right (N_one f) (Nat.cast_nonneg (α := ℝ) f.m)
  have hv := And.intro (firstReset_hit f) (reset_drift_small f)
  obtain ⟨d,hd,A,e,entering⟩ := enter h hv w (by linarith [f.mlarge] : 2*f.m ≤ H)
  obtain ⟨r,hr,B,q,train⟩ := reset_train h hv e (le_refl (repeats f))
    (by linarith [hd.2,f.mlarge] : (4*(repeats f : ℝ)+4)*f.m ≤ H-d)
  rw [destination,ite_eq_left rfl] at q
  have left : (f.m : ℝ) ≤ H-d-r := by linarith [hd.2,hr.2,f.mlarge]
  refine ⟨d+r,⟨by linarith [hd.1,hr.1],by linarith [f.mlarge]⟩,B,q,?_⟩
  intro cost tail
  rw [← sub_sub] at tail
  have top := close_cap h hv (drift_at_reset f).2 q left tail
  exact (entering _ (train _ top)).weaken (by linarith only [h.reset_cost])

end SquarePacking.WastedSpace.FourAngles
