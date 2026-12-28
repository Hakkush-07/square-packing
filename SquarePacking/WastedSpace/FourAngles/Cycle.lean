module

public import SquarePacking.WastedSpace.FourAngles.ResetRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Combining the ordinary run with its reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def rate (f : Frame) := (2 + 906 * eta f) * f.p

theorem rate_pos (f : Frame) : 0 < rate f :=
  mul_pos (by linarith [eta_pos f]) f.pp

theorem cycle {f : Frame} {W H : ℝ} (h : Scale f) (w : W ∈ band f (startWidth f))
    (height : 20 * (firstReset f : ℝ) * f.m ≤ H) :
    ∃ d ∈ Icc (f.m : ℝ) H, ∃ B ∈ band f (startWidth f), ∀ cost,
      Fills f B (H - d) 0 cost → Fills f W H 0 (rate f * d + cost) := by
  have j : 1 ≤ (firstReset f : ℝ) := by exact_mod_cast firstReset_pos f
  have m := Nat.cast_nonneg (α := ℝ) f.m
  have jm := mul_le_mul_of_nonneg_right j m
  obtain ⟨d,hd,q,run⟩ := ordinary_run h.tm h.slope w
  have a : (firstReset f : ℝ)*f.m ≤ d := by linarith [hd.1,f.mlarge]
  have b : (firstReset f : ℝ)*1000 ≤ (firstReset f : ℝ)*f.m :=
    mul_le_mul_of_nonneg_left f.mlarge (Nat.cast_nonneg _)
  obtain ⟨r,hr,B,bw,back⟩ := reset_run h q
    (show 10*(firstReset f : ℝ)*f.m ≤ H-d by linarith [hd.2,f.mlarge])
  refine ⟨d+r,⟨by linarith [hr.1],by linarith [hr.2]⟩,B,bw,?_⟩
  intro cost tail
  rw [← sub_sub] at tail
  have p := run H _ (by linarith [f.mlarge]) (back _ tail)
  have e := mul_le_mul_of_nonneg_right (reset_scale f).1 m
  have c : (f.m : ℝ)*eta f ≤ 5*f.p*d := by
    linarith only [e,mul_le_mul_of_nonneg_left a f.pnn]
  have g := mul_nonneg (rate_pos f).le hr.1
  unfold rate at g ⊢
  exact p.weaken (by linarith only [g,mul_le_mul_of_nonneg_right c (eta_pos f).le])

end SquarePacking.WastedSpace.FourAngles
