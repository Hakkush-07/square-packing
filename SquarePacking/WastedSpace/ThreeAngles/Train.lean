module

public import SquarePacking.WastedSpace.ThreeAngles.ResetStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning to the original width with scaled ramp and tent profiles -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (eta xi repeats)

open FourAngles (Profile resetWidth xi_pos)

variable {F : Layout} {W H v : ℝ}

/-- Scale the vertical displacement of the existing ramp and tent family.
The horizontal coordinate and the set of active slots stay unchanged. -/
def reduced {f : Frame} (g : Profile f) : Profile f where
  V x := 2/3*g.V x
  zero := by rw [g.zero,mul_zero]
  diff := by
    intro x y xy
    obtain ⟨a,b⟩ := g.diff xy
    constructor <;> linarith only [a,b]
  size := by
    intro x
    linarith only [g.size x,xi_pos f]
  cont := continuous_const.mul g.cont

def evenCut (F : Layout) (hv : v ∈ Icc (eta F.pos) (2 * eta F.pos))
    {j : ℕ} (hj : j ≤ repeats F.pos) :=
  reduced (FourAngles.evenCut F.scale hv hj)

def destination (F : Layout) (j : ℕ) :=
  if j = repeats F.pos then target F 0 else resetWidth F.pos

theorem start (F : Layout) : target F 0 ∈
    Icc ((F.pos.m : ℝ)-1-xi F.pos) (resetWidth F.pos-4*F.neg.t) := by
  unfold target resetWidth
  constructor <;> linarith only [F.tp,F.scale.px,F.pos.pp,F.neg.ht]

theorem reset_train (hv : v ∈ Icc (eta F.pos) (2 * eta F.pos))
    (w : W ∈ band F (resetWidth F.pos)) {j : ℕ} (hj : j ≤ repeats F.pos)
    (height : (4 * (j : ℝ) + 4) * F.pos.m ≤ H) :
    ∃ d ∈ Icc 0 (4 * (j : ℝ) * F.pos.m), ∃ B ∈ band F (destination F j), ∀ cost,
      Above F B (H-d) (evenCut F hv hj) v cost →
      Above F W H (evenCut F hv (Nat.zero_le _)) v (64*j*F.pos.m*xi F.pos + cost) := by
  induction j with
  | zero =>
    have p : 0 < repeats F.pos := by exact_mod_cast FourAngles.N_pos F.pos
    refine ⟨0,by simp,W,by simpa [destination,p.ne] using w,?_⟩
    intro cost t
    simpa using t
  | succ j ih =>
    rw [Nat.cast_succ] at height
    have lt : j < repeats F.pos := hj
    obtain ⟨d,hd,B,b,old⟩ := ih lt.le (by linarith [F.pos.mlarge])
    rw [destination,ite_eq_right lt.ne] at b
    let mid := reduced (FourAngles.profile F.scale hv lt.le
      (right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)))
    let rmp : Pulse F := ⟨FourAngles.rampPulse F.pos⟩
    let tri : Pulse F := ⟨FourAngles.tentPulse F.scale⟩
    have a : ∀ x, mid.V x = (evenCut F hv lt.le).V x - 2/3*rmp.u x + 2/3*rmp.u 0 := by
      intro x
      simp [mid,evenCut,FourAngles.evenCut,reduced,FourAngles.profile,FourAngles.shape,
        rmp,FourAngles.rampPulse,FourAngles.ramp,FourAngles.clip]
      ring
    obtain ⟨r,hr,C,c,first⟩ := reset_layer _ _ rmp a v (v+1) (resetWidth F.pos)
      (by simp [rmp,FourAngles.rampPulse,FourAngles.ramp,FourAngles.clip]; ring)
      ⟨by unfold resetWidth; linarith [xi_pos F.pos],le_rfl⟩ b
      (show 4*F.pos.m ≤ H-d by linarith [hd.2,F.pos.mlarge])
    have z : FourAngles.tent F.pos 0 = 0 := by
      simp [FourAngles.tent,FourAngles.clip,
        min_eq_left (zero_lt_one.trans (FourAngles.down_pos F.pos)).le]
    have q : ∀ x, (evenCut F hv hj).V x = mid.V x - 2/3*tri.u x + 2/3*tri.u 0 := by
      intro x
      simp [mid,evenCut,FourAngles.evenCut,reduced,FourAngles.profile,FourAngles.shape,
        tri,FourAngles.tentPulse,z]
      ring
    have lim : destination F (j+1) ∈
        Icc ((F.pos.m : ℝ)-1-xi F.pos) (resetWidth F.pos) := by
      have a := start F
      unfold destination
      split <;> constructor <;> linarith [a.1,a.2,F.neg.ht]
    obtain ⟨s,hs,D,e,second⟩ := reset_layer _ _ tri q (v+1) v _
      (by simp [tri,FourAngles.tentPulse,z])
      lim c (show 4*F.pos.m ≤ H-d-r by linarith [hr.2,hd.2])
    refine ⟨d+r+s,?_,D,e,?_⟩
    · rw [Nat.cast_succ]
      constructor <;> linarith [hs.1,hs.2,hr.1,hr.2,hd.1,hd.2,F.pos.mlarge]
    · intro cost tail
      rw [Nat.cast_succ,show 64*((j : ℝ)+1)*F.pos.m*xi F.pos + cost =
        64*j*F.pos.m*xi F.pos + (32*F.pos.m*xi F.pos + (32*F.pos.m*xi F.pos + cost)) by ring]
      apply old
      apply first
      apply second
      rwa [sub_sub,sub_sub,← add_assoc]

end SquarePacking.WastedSpace.ThreeAngles
