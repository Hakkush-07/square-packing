module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GapArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two fixed inner intervals at a staggered lower tile

Use the nominal overlap midpoints. Trimming twice the safety
margin at each end absorbs the change of transverse positions.
This keeps the lengths constant across a row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Triple where
  base : UnitSquare
  left : UnitSquare
  right : UnitSquare

namespace Triple

variable {T : Triple} {η p q : ℝ}

def xL (T : Triple) (q : ℝ) := T.base.center.1 - q / 2
def xR (T : Triple) (p : ℝ) := T.base.center.1 + p / 2

structure Aligned (T : Triple) (η p q : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1 / 10
  one : p + q = 1
  lp : 4 * η < p
  lq : 4 * η < q
  base : |T.base.angle| ≤ η / 64
  left : |T.left.angle| ≤ η / 64
  right : |T.right.angle| ≤ η / 64
  xleft : |T.base.center.1 - T.left.center.1 - q| ≤ η
  xright : |T.right.center.1 - T.base.center.1 - p| ≤ η
  yleft : |T.left.center.2 - T.base.center.2 - 1| ≤ η / 16
  yright : |T.right.center.2 - T.base.center.2 - 1| ≤ η / 16

theorem Aligned.segments (D : T.Aligned η p q) :
    Segment T.base T.left η (T.xL q) (p - 4 * η) ∧
    Segment T.base T.right η (T.xR p) (q - 4 * η) := by
  have pe := D.pos
  have one := D.one
  have lp := D.lp
  have lq := D.lq
  constructor
  · refine ⟨by linarith, ?_⟩
    intro x hx
    change x ∈ Icc (T.base.center.1 - q / 2 - (p - 4 * η) / 2)
      (T.base.center.1 - q / 2 + (p - 4 * η) / 2) at hx
    refine ⟨pe, D.small, D.base, D.left, D.yleft, ?_, ?_⟩ <;>
      apply abs_le.mpr <;> constructor <;> linarith [hx.1, hx.2, abs_le.mp D.xleft]
  refine ⟨by linarith, ?_⟩
  intro x hx
  change x ∈ Icc (T.base.center.1 + p / 2 - (q - 4 * η) / 2)
    (T.base.center.1 + p / 2 + (q - 4 * η) / 2) at hx
  refine ⟨pe, D.small, D.base, D.right, D.yright, ?_, ?_⟩ <;>
    apply abs_le.mpr <;> constructor <;> linarith [hx.1, hx.2, abs_le.mp D.xright]

def mL (T : Triple) (q : ℝ) := thickness T.base T.left (T.xL q)
def mR (T : Triple) (p : ℝ) := thickness T.base T.right (T.xR p)
def hL (T : Triple) (q : ℝ) := face T.left (-(1 / 2)) (T.base.center.1 - q)
def hR (T : Triple) (p : ℝ) := face T.right (-(1 / 2)) (T.base.center.1 + p)

def pitchTerm (T : Triple) (p q : ℝ) := T.hL q - T.hR p

/-- Evaluate the upper faces at the nominal upper centers.
The lower secant cancels exactly, with no angle expansion. -/
theorem balance (T : Triple) (one : p + q = 1) :
    2 * (T.mL q - T.mR p) = Real.tan T.base.angle + Real.tan T.right.angle +
      q * (Real.tan T.left.angle - Real.tan T.right.angle) + 2 * T.pitchTerm p q := by
  unfold mL mR thickness xL xR pitchTerm hL hR face
  linarith only [congrArg (fun x => x * Real.tan T.base.angle) one,
    congrArg (fun x => x * Real.tan T.right.angle) one]

end Triple

end SquarePacking.WastedSpace.SharpWaste.Charging
