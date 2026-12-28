module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightSweep
public import SquarePacking.WastedSpace.SharpWaste.Spans.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation on a moving strip outside the test region
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval
variable {ι : Type} {tile : ι → UnitSquare} {δ s h : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A hit : Set Point}

def stripOutside (Q : Tube tile δ) (A : Set Point) :=
  {z : Point | z.1 ∈ strip Q z.2 ∧ Q.d.physical z ∉ A}

theorem stripOutside_measurable (Q : Tube tile δ) (ma : MeasurableSet A) :
    MeasurableSet (stripOutside Q A) := by
  exact ((measurableSet_lt ((Q.F.continuous_trajectory _).measurable.comp measurable_snd)
    measurable_fst).inter (measurableSet_lt measurable_fst
      ((Q.F.continuous_trajectory _).measurable.comp measurable_snd))).inter
        (ma.compl.preimage Q.d.physical.continuous.measurable)

/-- Recover precisely the existing physical measure of a piece,
including the charges at its two endpoints. -/
theorem stripOutside_total (Q : Tube tile δ) (R : Work) (ν : Measure ℝ) (ma : MeasurableSet A) :
    (∫⁻ t, ∫⁻ x, (stripOutside Q A).indicator (fun _ => (1 : ℝ≥0∞)) (x,t) ∂volume ∂Q.withEnds R ν) =
      Q.physicalMass R ν Aᶜ := by
  have ms : MeasurableSet Q.strip :=
    (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_fst))
  have mm : Measurable (fun p : Point => Q.d.physical p.swap) :=
    Q.d.physical.continuous.measurable.comp measurable_swap
  have mz := ma.compl.preimage mm
  rw [Tube.physicalMass,Measure.map_apply mm ma.compl,Measure.restrict_apply mz,
    Measure.prod_apply (mz.inter ms)]
  apply lintegral_congr
  intro t
  let U := (fun x => (x,t)) ⁻¹' stripOutside Q A
  have m : MeasurableSet U :=
    (stripOutside_measurable Q ma).preimage (measurable_id'.prodMk measurable_const)
  change (∫⁻ x, U.indicator (fun _ => (1 : ℝ≥0∞)) x) = _
  rw [lintegral_indicator m,setLIntegral_const,one_mul]
  congr 1
  ext x
  exact and_comm

/-- An arbitrary cover of the starting parameters of paths meeting A. -/
def Visits (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (h : ℝ) (A hit : Set Point) :=
  ∀ z : Point, ∀ t ∈ uIcc z.1 (z.1 + h), d.physical (F.position t z.2,t) ∈ A → z ∈ hit

def pieceAt (Q : Tube tile δ) (R : Work) (z : Point) :=
  (strip Q z.2).indicator (fun _ => trace Q R z.2) z.1

theorem same_strip (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (ax : Q.d = d) (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s)
    (b t u : ℝ) :
    F.position u b ∈ strip Q u ↔ F.position t b ∈ strip Q t := by
  simpa only [move,F.label_position] using move_strip F hv ax t u (F.position t b)

/-- A piece can change on a path missing A only through its own
variation on the complement, with the two end atoms kept. -/
theorem piece_subflight (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (ax : Q.d = d) (law : TimeMeasure (Q.value R) R.first R.last ν)
    {z : Point}
    {a b : ℝ} (ha : a ∈ uIcc z.1 (z.1 + h)) (hb : b ∈ uIcc z.1 (z.1 + h))
    (miss : ∀ t ∈ uIcc b a, d.physical (F.position t z.2, t) ∉ A) :
    flightWeight F h z *
      ENNReal.ofReal |pieceAt Q R (F.position a z.2,a) - pieceAt Q R (F.position b z.2,b)| ≤
      flightBill F (Q.withEnds R ν) ((stripOutside Q A).indicator fun _ => 1) h z := by
  have move' := same_strip hv ax F z.2 b
  simp only [pieceAt]
  by_cases live : F.position b z.2 ∈ strip Q b
  · rw [indicator_of_mem ((move' _).mpr live),indicator_of_mem live,abs_sub_comm]
    apply (mul_le_mul_right ((trace_change law b a).trans
      (measure_mono inter_subset_left)) (flightWeight F h z)).trans
    rw [← setLIntegral_const]
    have sub := uIcc_subset_Icc hb ha
    apply le_trans _ (lintegral_mono_set (μ := Q.withEnds R ν) sub)
    apply setLIntegral_mono' measurableSet_uIcc
    intro t ht
    have m : (F.position t z.2,t) ∈ stripOutside Q A := by
      refine ⟨(move' t).mpr live,?_⟩
      rw [ax]
      exact miss t ht
    rw [indicator_of_mem m,mul_one]
    exact weight_le_at F (sub ht)
  rw [indicator_of_notMem (mt (move' _).mp live),indicator_of_notMem live]
  simp

theorem piece_flight (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (ax : Q.d = d) (law : TimeMeasure (Q.value R) R.first R.last ν)
    (cover : Visits d F h A hit) {z : Point} (o : z ∉ hit)
    {a b : ℝ} (ha : a ∈ uIcc z.1 (z.1 + h)) (hb : b ∈ uIcc z.1 (z.1 + h)) :
    flightWeight F h z *
      ENNReal.ofReal |pieceAt Q R (F.position a z.2,a) - pieceAt Q R (F.position b z.2,b)| ≤
      flightBill F (Q.withEnds R ν) ((stripOutside Q A).indicator fun _ => 1) h z := by
  exact piece_subflight hv ax law ha hb fun t ht m =>
    o (cover z t (uIcc_subset_Icc hb ha ht) m)

end SquarePacking.WastedSpace.SharpWaste.Gap
