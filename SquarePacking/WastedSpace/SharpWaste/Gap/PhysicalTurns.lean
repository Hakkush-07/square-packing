module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafDerivative
import Mathlib.Tactic.Ring

/-! # The two endpoint terms in the physical derivative of accumulated turns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

/-- Point on the leaf with label a, at physical abscissa x. -/
def onLeaf (G : TransverseFlow w r) (a x : ℝ) : Point := (x,G.position x a)

def carryX (F : TransverseFlow v s) (G : TransverseFlow w r) (a b : ℝ) :=
  leafX F G b ∘ crossingLabel G F a

def carryRate (F : TransverseFlow v s) (G : TransverseFlow w r) (a b x : ℝ) :=
  leafSpeed F G b (crossingLabel G F a x) * crossingRate G F a x

def physicalTurns (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ) (a b : ℝ) :=
  leafTurns F G g a b ∘ crossingLabel G F a

def physicalInner (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ) (a b x : ℝ) :=
  let y := crossingLabel G F a x
  innerTurns F g y (leafTime F G a y) (leafTime F G b y) * crossingRate G F a x

def endRate (G : TransverseFlow w r) (g : Point → ℝ) (a x : ℝ) :=
  w (onLeaf G a x).swap * g (onLeaf G a x)

def physicalRate (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ) (a b x : ℝ) :=
  physicalInner F G g a b x + endRate G g b (carryX F G a b x) * carryRate F G a b x -
    endRate G g a x

theorem carry_positive (F : TransverseFlow v s) (G : TransverseFlow w r) (a b x : ℝ) :
    0 < carryRate F G a b x :=
  mul_pos (inv_pos.mpr (crossing_positive ..)) (crossing_positive ..)

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem carry_derivative (a b x : ℝ) : HasDerivAt (carryX F G a b) (carryRate F G a b x) x :=
  (h.x_derivative b _).comp x (crossing_derivative G F h.smooth h.normal a x)

theorem path_on_leaf (a y : ℝ) :
    F.sectionPath y (leafTime F G a y) = onLeaf G a (leafX F G a y) := by
  rw [TransverseFlow.sectionPath,h.along]
  rfl

theorem rate_eq (g : Point → ℝ) (a b x : ℝ) : physicalRate F G g a b x =
    leafTurnsRate F G g a b (crossingLabel G F a x) * crossingRate G F a x := by
  have inv : leafSpeed F G a (crossingLabel G F a x) * crossingRate G F a x = 1 := by
    rw [leafSpeed,h.leaf_inverse,inv_mul_cancel₀ (crossing_positive ..).ne']
  unfold physicalRate physicalInner leafTurnsRate carryRate carryX turnDerivative timeSpeed
  simp only [h.path_on_leaf]
  simp only [h.leaf_inverse,Function.comp_apply,leafTime,endRate,onLeaf,Prod.swap_prod_mk]
  rw [sub_mul,add_mul,mul_right_comm (_ * leafSpeed F G a _),mul_assoc _ (leafSpeed F G a _),
    inv,mul_one]
  ring

/-- Physical derivative between two curved leaves, in either time order.
The last endpoint carries the derivative of the return map. -/
theorem physical_derivative (hg : ContDiff ℝ 1 g) (a b x : ℝ) :
    HasDerivAt (physicalTurns F G g a b) (physicalRate F G g a b x) x := by
  rw [h.rate_eq]
  exact (h.turns_derivative hg a b _).comp x (crossing_derivative G F h.smooth h.normal a x)

theorem physical_continuous (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    Continuous (physicalRate F G g a b) := by
  simp_rw [show physicalRate F G g a b = _ from funext (h.rate_eq g a b)]
  exact ((h.rate_turns_continuous hg a b).comp (h.crossing_continuous a)).mul
    (h.rate_continuous a)

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
