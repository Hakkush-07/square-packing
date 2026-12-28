module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RawFlight
import Mathlib.Tactic.Linarith

/-! # Total bad area on disjoint flights with label-dependent endpoints -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {n : ℕ} {L p : ℝ} {P : Packing (Fin n) L L}
    {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s} {d : TransportDirection}
    {Q : Set Point} {bit : Point → ℝ} {a b l : ℝ}

theorem visit_measurable (hv : ContDiff ℝ 1 v) (mq : MeasurableSet Q)
    {a b : ℝ → ℝ} (ma : Measurable a) (mb : Measurable b) :
    Measurable (fun l => visitCost F Q l (a l) (b l)) := by
  have md : Measurable (Function.uncurry (visitRate F Q)) :=
    ((F.continuous_jacobian hv).measurable.comp measurable_swap).ennreal_ofReal.mul
      ((measurable_const.indicator mq).comp
        ((F.continuous_position.measurable.comp measurable_swap).prodMk measurable_snd))
  have m : MeasurableSet {p : Point | p.2 ∈ uIoc (a p.1) (b p.1)} :=
    (measurableSet_lt ((ma.min mb).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((ma.max mb).comp measurable_fst))
  have hm : Measurable (Function.uncurry fun y =>
      (uIoc (a y) (b y)).indicator (visitRate F Q y)) := md.indicator m
  simpa only [visitCost,lintegral_indicator measurableSet_uIoc] using
    hm.lintegral_prod_right (ν := volume)

theorem visit_area (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (mq : MeasurableSet Q) {I : Finset ℕ} {a b : ℕ → ℝ → ℝ}
    (ma : ∀ i, Measurable (a i)) (mb : ∀ i, Measurable (b i))
    (ord : ∀ l, SeparatedSteps I (fun i => a i l) (fun i => b i l)) :
    (∑ i ∈ I, ∫⁻ l, visitCost F Q l (a i l) (b i l)) ≤ volume Q := by
  let g := Q.indicator (fun _ => (1 : ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator mq
  rw [← lintegral_finsetSum _ (fun i _ => visit_measurable hv mq (ma i) (mb i))]
  calc
    _ ≤ ∫⁻ l, alongLabel F volume g l :=
      lintegral_mono fun l => (ord l).incoming volume (visitRate F Q l)
    _ = ∫⁻ t, ∫⁻ x, g (x,t) := (along_label hv mg).2
    _ = ∫⁻ z, g z := by
      rw [Measure.volume_eq_prod,lintegral_prod_symm _ mg.aemeasurable]
    _ = volume Q := by rw [lintegral_indicator mq,setLIntegral_const,one_mul]

end SquarePacking.WastedSpace.SharpWaste.Gap
