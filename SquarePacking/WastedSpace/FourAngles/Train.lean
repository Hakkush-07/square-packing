module

public import SquarePacking.WastedSpace.FourAngles.ResetLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Consecutive ramp and tent layers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H v : ℝ}

def evenCut (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    {j : ℕ} (hj : j ≤ repeats f) :=
  profile h hv hj (left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))

def destination (f : Frame) (j : ℕ) :=
  if j = repeats f then startWidth f else resetWidth f

theorem reset_train (h : Scale f) (hv : v ∈ Icc (eta f) (2 * eta f))
    (w : W ∈ band f (resetWidth f)) {j : ℕ} (hj : j ≤ repeats f)
    (height : (4 * (j : ℝ) + 4) * f.m ≤ H) :
    ∃ d ∈ Icc 0 (4 * (j : ℝ) * f.m), ∃ B ∈ band f (destination f j), ∀ cost,
      Above f B (H - d) (evenCut h hv hj) v cost →
      Above f W H (evenCut h hv (Nat.zero_le _)) v (64 * j * f.m * xi f + cost) := by
  induction j with
  | zero =>
    have p : 0 < repeats f := by exact_mod_cast N_pos f
    refine ⟨0,by simp,W,by simpa [destination,p.ne] using w,?_⟩
    intro cost t
    simpa using t
  | succ j ih =>
    rw [Nat.cast_succ] at height
    have lt : j < repeats f := hj
    obtain ⟨d,hd,B,b,old⟩ := ih lt.le (by linarith [f.mlarge])
    rw [destination,ite_eq_right lt.ne] at b
    let mid := profile h hv lt.le (right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
    have a : ∀ x, mid.V x = (evenCut h hv lt.le).V x - (rampPulse f).u x + (rampPulse f).u 0 := by
      intro x
      change shape f v j 1 x = shape f v j 0 x - ramp f x + ramp f 0
      simp [shape,ramp,clip]
      ring
    obtain ⟨r,hr,C,c,first⟩ := reset_layer h _ _ _ a v (v+1) (resetWidth f)
      (by simp [rampPulse,ramp,clip]; ring)
      ⟨by unfold resetWidth; linarith [xi_pos f],le_rfl⟩ b
      (show 4*f.m ≤ H-d by linarith [hd.2,f.mlarge])
    have q : ∀ x, (evenCut h hv hj).V x = mid.V x - (tentPulse h).u x + (tentPulse h).u 0 := by
      intro x
      change shape f v (j+1) 0 x = shape f v j 1 x - tent f x + tent f 0
      have z : tent f 0 = 0 := by
        simp [tent,clip,min_eq_left (zero_lt_one.trans (down_pos f)).le]
      rw [z]
      unfold shape
      push_cast
      ring
    have lim : destination f (j+1) ∈ Icc ((f.m : ℝ)-1) (resetWidth f) := by
      have a := h.start
      unfold destination
      split <;> constructor <;> linarith [a.1,a.2,f.ht]
    obtain ⟨s,hs,D,e,second⟩ := reset_layer h _ _ _ q (v+1) v _
      (by simp [tentPulse,tent,clip,min_eq_left (zero_lt_one.trans (down_pos f)).le])
      lim c (show 4*f.m ≤ H-d-r by linarith [hr.2,hd.2])
    refine ⟨d+r+s,?_,D,e,?_⟩
    · rw [Nat.cast_succ]
      constructor <;> linarith [hs.1,hs.2,hr.1,hr.2,hd.1,hd.2]
    · intro cost tail
      rw [Nat.cast_succ,show 64*((j : ℝ)+1)*f.m*xi f + cost =
        64*j*f.m*xi f + (32*f.m*xi f + (32*f.m*xi f + cost)) by ring]
      apply old
      apply first
      apply second
      rwa [sub_sub,sub_sub,← add_assoc]

end SquarePacking.WastedSpace.FourAngles
