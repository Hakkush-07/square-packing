module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TurnArea
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Ring

/-! # Time derivatives of both curved ends in entering coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def leafSpeed (F : TransverseFlow v s) (G : TransverseFlow w r) (c y : ℝ) :=
  (crossingRate G F c (leafX F G c y))⁻¹

def timeSpeed (F : TransverseFlow v s) (G : TransverseFlow w r) (c y : ℝ) :=
  w (leafTime F G c y,leafX F G c y) * leafSpeed F G c y

def leafTurns (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ) (a b y : ℝ) :=
  flightTurns F g y (leafTime F G a y) (leafTime F G b y)

def leafTurnsRate (F : TransverseFlow v s) (G : TransverseFlow w r) (g : Point → ℝ) (a b y : ℝ) :=
  turnDerivative F g y (leafTime F G a y) (leafTime F G b y)
    (timeSpeed F G a y) (timeSpeed F G b y)

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem crossing_continuous (c : ℝ) : Continuous (crossingLabel G F c) :=
  continuous_iff_continuousAt.mpr fun x =>
    (crossing_derivative G F h.smooth h.normal c x).continuousAt

theorem rate_continuous (c : ℝ) : Continuous (crossingRate G F c) :=
  (continuous_const.add
    ((h.other.continuous.comp ((G.continuous_trajectory c).prodMk continuous_id')).pow 2)).div
      ((F.continuous_jacobian h.smooth).comp
        ((G.continuous_trajectory c).prodMk (h.crossing_continuous c)))
      (fun _ => (F.jacobian_pos ..).ne')

theorem x_continuous (c : ℝ) : Continuous (leafX F G c) :=
  (h.ordered_x c).monotone.continuous_of_surjective (fun x => ⟨_,h.leaf_inverse c x⟩)

theorem speed_continuous (c : ℝ) : Continuous (leafSpeed F G c) :=
  ((h.rate_continuous c).comp (h.x_continuous c)).inv₀ (fun _ => (crossing_positive ..).ne')

theorem x_derivative (c y : ℝ) : HasDerivAt (leafX F G c) (leafSpeed F G c y) y :=
  HasDerivAt.of_local_left_inverse (h.x_continuous c).continuousAt
    (crossing_derivative G F h.smooth h.normal c _) (crossing_positive ..).ne'
    (.of_forall (h.leaf_label c))

theorem time_continuous (c : ℝ) : Continuous (leafTime F G c) :=
  (G.continuous_trajectory c).comp (h.x_continuous c)

theorem time_speed_continuous (c : ℝ) : Continuous (timeSpeed F G c) :=
  (h.other.continuous.comp ((h.time_continuous c).prodMk (h.x_continuous c))).mul
    (h.speed_continuous c)

theorem time_derivative (c y : ℝ) : HasDerivAt (leafTime F G c) (timeSpeed F G c y) y :=
  (G.velocity _ c).comp y (h.x_derivative c y)

theorem turns_derivative (hg : ContDiff ℝ 1 g) (a b y : ℝ) :
    HasDerivAt (leafTurns F G g a b) (leafTurnsRate F G g a b y) y :=
  moving_turns F h.smooth hg (h.time_derivative a y) (h.time_derivative b y)

theorem rate_turns_continuous (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    Continuous (leafTurnsRate F G g a b) := by
  have rate (c : ℝ) : Continuous (fun y => g (F.sectionPath y (leafTime F G c y))) :=
    hg.continuous.comp ((F.continuous_position.comp
      ((h.time_continuous c).prodMk continuous_id')).prodMk (h.time_continuous c))
  exact ((inner_continuous F h.smooth hg (h.time_continuous a) (h.time_continuous b)).add
    ((h.time_speed_continuous b).mul (rate b))).sub ((h.time_speed_continuous a).mul (rate a))

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
