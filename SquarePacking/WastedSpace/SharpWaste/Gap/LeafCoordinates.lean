module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StepFlux
public import SquarePacking.WastedSpace.SharpWaste.Gap.CrossFlux
import Mathlib.Tactic.Linarith

/-! # Physical coordinates of an observation on a transverse trajectory -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

structure TransversePair {v w : Point → ℝ} (F : TransverseFlow v s)
    (G : TransverseFlow w r) : Prop where
  smooth : ContDiff ℝ 1 v
  other : ContDiff ℝ 1 w
  normal : ∀ z, v z.swap = -w z
  slow : ∀ z, |v z| ≤ 1 / 2

/-- F carries the material in time. G carries the sampled leaves.
The first label c belongs to G, the second y to F. -/
def leafX (F : TransverseFlow v s) (G : TransverseFlow w r) (c : ℝ) :=
  Function.invFun (crossingLabel G F c)

def leafTime (F : TransverseFlow v s) (G : TransverseFlow w r) (c y : ℝ) :=
  G.position (leafX F G c y) c

def leafJac (F : TransverseFlow v s) (G : TransverseFlow w r) (c y : ℝ) :=
  ENNReal.ofReal (F.jacobian (leafTime F G c y) y)

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem symm : TransversePair G F := by
  refine ⟨h.other,h.smooth,fun z => ?_,fun z => ?_⟩
  · rw [← neg_eq_iff_eq_neg.mpr (h.normal z.swap),Prod.swap_swap]
  simpa only [h.normal,abs_neg] using h.slow z.swap

theorem labels (c : ℝ) : Function.Bijective (crossingLabel G F c) := by
  refine ⟨(crossing_increasing G F h.smooth h.normal c).injective,?_⟩
  intro y
  let k : NNReal := ⟨1 / 2,by norm_num⟩
  have hk : k < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hc : ContractingWith (k * k) ((fun t => F.position t y) ∘ (fun t => G.position t c)) := by
    refine ⟨(mul_le_of_le_one_right (show 0 ≤ k from bot_le) hk.le).trans_lt hk,?_⟩
    exact (F.lipschitz_trajectory (L := k) (fun z => (Real.norm_eq_abs _).trans_le
      (h.slow z)) y).comp (G.lipschitz_trajectory (L := k)
        (fun z => (Real.norm_eq_abs _).trans_le (h.symm.slow z)) c)
  let x := ContractingWith.fixedPoint _ hc
  have hx : F.position (G.position x c) y = x := hc.fixedPoint_isFixedPt
  refine ⟨x,?_⟩
  have eq := F.label_position (G.position x c) y
  rw [hx] at eq
  exact eq

theorem leaf_inverse (c x : ℝ) : leafX F G c (crossingLabel G F c x) = x :=
  Function.leftInverse_invFun (h.labels c).1 x

theorem leaf_label (c y : ℝ) : crossingLabel G F c (leafX F G c y) = y :=
  Function.rightInverse_invFun (h.labels c).2 y

theorem along (c y : ℝ) : F.position (leafTime F G c y) y = leafX F G c y := by
  have e := F.position_label (leafX F G c y,leafTime F G c y)
  change F.position (leafTime F G c y) (crossingLabel G F c (leafX F G c y)) = _ at e
  rwa [h.leaf_label] at e

theorem across_label (c y : ℝ) : crossingLabel F G y (leafTime F G c y) = c := by
  rw [crossingLabel,h.along]
  exact G.label_position _ _

theorem ordered_time (y : ℝ) : StrictMono (fun c => leafTime F G c y) := by
  intro a b ab
  apply (crossing_increasing F G h.other h.symm.normal y).lt_iff_lt.mp
  rwa [h.across_label,h.across_label]

theorem ordered_x (c : ℝ) : StrictMono (leafX F G c) := by
  intro a b ab
  apply (crossing_increasing G F h.smooth h.normal c).lt_iff_lt.mp
  rwa [h.leaf_label,h.leaf_label]

theorem time_measurable (c : ℝ) : Measurable (leafTime F G c) :=
  G.continuous_position.measurable.comp
    ((h.ordered_x c).monotone.measurable.prodMk measurable_const)

theorem jac_measurable (c : ℝ) : Measurable (leafJac F G c) :=
  ((F.continuous_jacobian h.smooth).measurable.comp
    ((h.time_measurable c).prodMk measurable_id')).ennreal_ofReal

theorem separated {a b : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a b)
    (y : ℝ) : SeparatedSteps I (fun i => leafTime F G (a i) y)
      (fun i => leafTime F G (b i) y) := by
  intro i hi j hj ne
  have m := (h.ordered_time y).monotone
  simpa only [m.map_min,m.map_max] using (ord i hi j hj ne).imp (@m _ _) (@m _ _)

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
