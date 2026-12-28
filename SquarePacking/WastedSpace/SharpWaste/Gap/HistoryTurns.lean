module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BinaryTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.OriginHistory
import Mathlib.Tactic.Linarith

/-! # Pulling the observed high intervals and turning times to the first leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real ThreeAngles
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n : ℕ} {L cut τ γ σ : ℝ} {P : Packing (Fin n) L L}

/-- The reading at a, expressed in the physical coordinates of the block start o. -/
def Snapshot.pull (A : Snapshot L cut τ) (F : TransverseFlow v s) (G : TransverseFlow w r)
    (o a : ℝ) (side : Bool) := carryX F G o a ⁻¹' A.run side

theorem TransversePair.carry_mono (h : TransversePair F G) (a b : ℝ) :
    StrictMono (carryX F G a b) :=
  (h.ordered_x b).comp (crossing_increasing G F h.smooth h.normal a)

theorem TransversePair.carry_undo (h : TransversePair F G) (a b x : ℝ) :
    carryX F G b a (carryX F G a b x) = x := by
  simp only [carryX,Function.comp_apply,h.leaf_label,h.leaf_inverse]

theorem Snapshot.pull_interval (A : Snapshot L cut τ) (h : TransversePair F G)
    (o a : ℝ) (side : Bool) : OrdConnected (A.pull F G o a side) :=
  (A.interval side).preimage_mono (h.carry_mono o a).monotone

theorem Snapshot.pull_bounds (A : Snapshot L cut τ) (h : TransversePair F G)
    (hc : cut ∈ Icc 0 L) (o a : ℝ) (side : Bool) :
    BddBelow (A.pull F G o a side) ∧ BddAbove (A.pull F G o a side) := by
  have bound : A.run side ⊆ Icc 0 L := by
    cases side
    · exact A.below.trans (Icc_subset_Icc le_rfl hc.2)
    exact A.above.trans (Icc_subset_Icc hc.1 le_rfl)
  refine ⟨⟨carryX F G a o 0,fun x hx => ?_⟩,⟨carryX F G a o L,fun x hx => ?_⟩⟩
  · exact ((h.carry_mono a o).monotone (bound hx).1).trans_eq (h.carry_undo o a x)
  exact (h.carry_undo o a x).symm.trans_le ((h.carry_mono a o).monotone (bound hx).2)

/-- Measurability also for the discontinuous binary source. -/
theorem TransversePair.leaf_turns_measurable (h : TransversePair F G)
    {q : Point → ℝ} (mq : Measurable q) (a b : ℝ) : Measurable (leafTurns F G q a b) := by
  have part (c d : ℝ) : Measurable (fun y =>
      ∫ t in Ioc (leafTime F G c y) (leafTime F G d y), q (F.sectionPath y t)) := by
    have mp : Measurable (fun p : Point => q (F.sectionPath p.1 p.2)) :=
      mq.comp ((F.continuous_position.measurable.comp measurable_swap).prodMk measurable_snd)
    have region : MeasurableSet {p : Point | p.2 ∈ Ioc (leafTime F G c p.1) (leafTime F G d p.1)} :=
      (measurableSet_lt ((h.time_measurable c).comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((h.time_measurable d).comp measurable_fst))
    have m : Measurable (Function.uncurry fun y t =>
        (Ioc (leafTime F G c y) (leafTime F G d y)).indicator
          (fun u => q (F.sectionPath y u)) t) := by
      convert mp.indicator region using 1
      ext ⟨y,t⟩
      simp [indicator]
    simpa only [integral_indicator measurableSet_Ioc] using
      (m.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  exact (part a b).sub (part b a)

/-- Signed duration in turns, as seen by the path starting at physical coordinate x. -/
def stepTurns (F : TransverseFlow v s) (G : TransverseFlow w r) (γ o a b x : ℝ) :=
  let y := crossingLabel G F o x
  (1 - cos γ) * (leafTime F G b y - leafTime F G a y)

theorem TransversePair.step_turns_measurable (h : TransversePair F G) (γ o a b : ℝ) :
    Measurable (stepTurns F G γ o a b) :=
  measurable_const.mul (((h.time_measurable b).sub (h.time_measurable a)).comp
    (h.crossing_continuous o).measurable)

theorem TransversePair.turn_error_integral (h : TransversePair F G) (o : ℝ)
    {X : Set ℝ} (mx : MeasurableSet X) (E : ℝ → ℝ≥0∞) :
    (∫⁻ x in X, E (crossingLabel G F o x)) ≤
      ∫⁻ y in leafX F G o ⁻¹' X, leafJac F G o y * E y := by
  have eq : leafX F G o ⁻¹' X = crossingLabel G F o '' X := by
    ext y
    constructor
    · intro hy
      exact ⟨_,hy,h.leaf_label o y⟩
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,h.leaf_inverse]
  rw [eq,lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F o) mx
    (fun x _ => (crossing_derivative G F h.smooth h.normal o x).hasDerivWithinAt)
    (h.labels o).1.injOn]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← mul_assoc,abs_of_pos (crossing_positive ..),leafJac,leafTime,h.leaf_inverse,
    ← ENNReal.ofReal_mul (crossing_positive ..).le,crossingRate,
    div_mul_cancel₀ _ (F.jacobian_pos ..).ne']
  apply le_mul_of_one_le_left zero_le
  exact ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (sq_nonneg _))

end SquarePacking.WastedSpace.SharpWaste.Gap
