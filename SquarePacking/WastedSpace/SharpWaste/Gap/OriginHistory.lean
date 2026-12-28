module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OriginCuts
public import SquarePacking.WastedSpace.SharpWaste.Gap.StepHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Predictions in the chosen span with the first flux of the block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n : ℕ} {L p cut τ : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection} {Q : Set Point} {bit : Point → ℝ}
    {A : Snapshot L cut τ} {a b D : ℝ}
variable {o l : ℝ} {side : Bool}

theorem span_prediction (A : Snapshot L cut τ) (hc : cut ∈ Icc 0 L)
    (inside : leafX F G a l ∈ insideSpan L cut side) :
    leafX F G a l ∈ Icc 0 L ∧
    (A.run false ∪ A.run true).indicator (fun _ => (1 : ℝ)) (leafX F G a l) =
      (A.labels F G a side).indicator (fun _ => (1 : ℝ)) l := by
  cases side
  · change leafX F G a l ∈ Ioo 0 cut at inside
    have out : leafX F G a l ∉ A.run true := fun m => inside.2.not_ge (A.above m).1
    refine ⟨⟨inside.1.le,inside.2.le.trans hc.2⟩,?_⟩
    by_cases h : leafX F G a l ∈ A.run false <;> simp [Snapshot.labels,h,out]
  change leafX F G a l ∈ Ioo cut L at inside
  have out : leafX F G a l ∉ A.run false := fun m => inside.1.not_ge (A.below m).2
  refine ⟨⟨hc.1.trans inside.1.le,inside.2.le⟩,?_⟩
  by_cases h : leafX F G a l ∈ A.run true <;> simp [Snapshot.labels,h,out]

/-- Restrict to initial anchors which have stayed on the chosen side
at the start of the step. The cost of the others is in span_charge. -/
def originHistory (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (F : TransverseFlow v s) (G : TransverseFlow w r) (A : Snapshot L cut τ)
    (side : Bool) (o a b l : ℝ) :=
  let U := (leafX F G o ⁻¹' insideSpan L cut side) \ changedSpan F G L cut o a
  let pred := (A.labels F G a side).indicator (fun _ => (1 : ℝ)) l
  U.indicator (fun _ => ∫⁻ t in uIoc (leafTime F G a l) (leafTime F G b l),
    leafJac F G o l * bitError P d p pred (F.position t l, t)) l

theorem origin_step (pair : TransversePair F G) (hc : cut ∈ Icc 0 L)
    (short : ∀ l, leafX F G a l ∈ Icc 0 L →
      |leafTime F G b l - leafTime F G a l| ≤ D) :
    originHistory P d p F G A side o a b l ≤
      stepHistory P d p F G A a b l + ENNReal.ofReal D * leafFlux F G o a l := by
  let U := (leafX F G o ⁻¹' insideSpan L cut side) \ changedSpan F G L cut o a
  let pred := (A.labels F G a side).indicator (fun _ => (1 : ℝ)) l
  have valid : pred ∈ Icc (0 : ℝ) 1 := by
    by_cases hit : l ∈ A.labels F G a side <;> simp [pred,hit]
  unfold originHistory
  by_cases good : l ∈ U
  · have hit := same_span (side := side) (show leafX F G o l ∈ _ from good.1) good.2
    obtain ⟨board,eq⟩ := span_prediction A hc hit
    dsimp only
    rw [indicator_of_mem good,stepHistory,indicator_of_mem board,eq]
    let I := uIoc (leafTime F G a l) (leafTime F G b l)
    have len : volume I ≤ ENNReal.ofReal D := by
      unfold I
      rw [uIoc,Real.volume_Ioc,max_sub_min_eq_abs]
      exact ENNReal.ofReal_le_ofReal (short l board)
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_left len _))
    rw [mul_comm (volume I),← setLIntegral_const,rawFlight,
      ← lintegral_add_right _ measurable_const]
    apply lintegral_mono
    intro t
    have jac : leafJac F G o l ≤ leafJac F G a l + leafFlux F G o a l :=
      step_jacobian pair.smooth left_mem_uIcc right_mem_uIcc
    apply (mul_le_mul_left jac _).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (bit_error_le valid _))
  dsimp only
  rw [indicator_of_notMem good]
  exact zero_le

theorem origin_history (pair : TransversePair F G)
    {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))
    {c : ℕ → ℝ} (ord : Monotone c ∨ Antitone c) (pn : 0 < N) (hc : cut ∈ Icc 0 L)
    (U : ℕ → Snapshot L cut τ) (side : Bool)
    (short : ∀ i ∈ C.steps (stepStarts n N X), ∀ l, leafX F G (c (C.node i)) l ∈ Icc 0 L →
      |leafTime F G (c (C.node (i + 1))) l - leafTime F G (c (C.node i)) l| ≤ D) :
    let I := C.steps (stepStarts n N X)
    (∑ i ∈ I, ∫⁻ l, originHistory P d p F G (U i) side
      (c (C.origin i)) (c (C.node i)) (c (C.node (i + 1))) l) ≤
      (∑ i ∈ I, ∫⁻ l, stepHistory P d p F G (U i) (c (C.node i)) (c (C.node (i + 1))) l) +
        ENNReal.ofReal D * (N * ∫⁻ t, lineFlux v t) := by
  intro I
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (origin_flux pair C ord pn) _))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have m := pair.leaf_flux_measurable (c (C.origin i)) (c (C.node i))
  have m' : Measurable (fun l => ENNReal.ofReal D * leafFlux F G (c (C.origin i))
      (c (C.node i)) l) := measurable_const.mul m
  rw [← lintegral_const_mul _ m,← lintegral_add_right _ m']
  exact lintegral_mono fun _ => origin_step pair hc (short i hi)

end SquarePacking.WastedSpace.SharpWaste.Gap
