module

public import SquarePacking.WastedSpace.FourAngles.CapCount
public import SquarePacking.WastedSpace.FourAngles.Optimized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two slopes of the three-orientation construction -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

/-- The positive rows use the reciprocal frame q = 1/m. The central stacks
and sloping columns use the steeper wall t = 3q/2. -/
structure Layout where
  pos : Frame
  neg : Frame
  scale : FourAngles.Scale pos
  ratio : neg.t = 3 / 2 * pos.t

def angles (F : Layout) : Finset ℝ := {0, F.neg.β, F.pos.γ}

theorem angles_card (F : Layout) : (angles F).card ≤ 3 := by
  unfold angles
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  simp

namespace Layout

variable (F : Layout)

theorem tm : F.neg.t * F.pos.m = 3/2 := by
  rw [F.ratio, mul_assoc, F.scale.tm, mul_one]

theorem q_le : F.pos.t ≤ F.neg.t := by linarith [F.ratio, F.pos.ht]

theorem small : F.neg.t ≤ 1/1000000 := F.neg.small

theorem tp : 60 * F.neg.t ≤ F.pos.p := by
  linarith only [F.pos.t_le,F.pos.ht,F.ratio]

theorem mtt : F.pos.m * F.neg.t ^ 2 ≤ 2 * F.neg.t := by
  linarith only [congrArg (fun x => x * F.neg.t) F.tm,F.neg.ht]

theorem p2 : F.pos.p ^ 2 ≤ 2 * F.neg.t := by
  linarith only [F.q_le, FourAngles.Layer.p_sq F.pos]

theorem slopes {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 2) :
    F.pos.s - F.pos.t * v ∈ Icc 0 F.pos.s ∧
    F.pos.s - F.pos.t * v ∈ Icc (F.pos.p - 2 * F.neg.t) (F.pos.p + F.neg.t) := by
  obtain ⟨a,b,c⟩ := FourAngles.Layer.slopes (f := F.pos) hv
  exact ⟨a,by linarith only [b,F.q_le],by linarith only [c,F.q_le]⟩

end Layout

end SquarePacking.WastedSpace.ThreeAngles
