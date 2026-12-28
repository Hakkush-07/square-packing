module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StepHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a sampled high prediction to exceptional area -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {n : ℕ} {L p cut τ D a b : ℝ} {P : Packing (Fin n) L L} {d : TransportDirection}
    {A : Snapshot L cut τ}

/-- A vertical section through a physical strip and a material path
through the same point assign it to the same pair of observations. -/
theorem TransversePair.strip_time (h : TransversePair F G) {t l : ℝ}
    (mem : t ∈ uIoc (G.position (F.position t l) a) (G.position (F.position t l) b)) :
    t ∈ uIoc (leafTime F G a l) (leafTime F G b l) := by
  have m := G.strictMono_position (F.position t l)
  have c := crossing_increasing F G h.other h.symm.normal l
  have eq : G.position (F.position t l) (crossingLabel F G l t) = t :=
    G.position_label (t,F.position t l)
  have loc : crossingLabel F G l t ∈ uIoc a b := by
    obtain ⟨lo,hi⟩ := mem
    constructor
    · apply m.lt_iff_lt.mp
      rwa [m.monotone.map_min,eq]
    apply m.le_iff_le.mp
    rwa [m.monotone.map_max,eq]
  constructor
  · apply c.lt_iff_lt.mp
    rw [c.monotone.map_min,h.across_label,h.across_label]
    exact loc.1
  apply c.le_iff_le.mp
  rw [c.monotone.map_max,h.across_label,h.across_label]
  exact loc.2

/-- Inside the board, count points where the preceding interval
predicts a high tile but the packing has none. -/
def missedStrip (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (F : TransverseFlow v s) (G : TransverseFlow w r) (A : Snapshot L cut τ) (a b : ℝ) :=
  {z ∈ rect L L | high P d p z ≠ 1 ∧ z.2 ∈ uIoc (G.position z.1 a) (G.position z.1 b) ∧
    leafX F G a (F.label z) ∈ Icc 0 L ∩ (A.run false ∪ A.run true)}

theorem measurable_missed (h : TransversePair F G) :
    MeasurableSet (missedStrip P d p F G A a b) := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun z => (F.hasFDerivAt_label h.smooth z).continuousAt
  have m (u : ℝ) : Measurable (fun z : Point => G.position z.1 u) :=
    ((G.continuous_trajectory u).comp continuous_fst).measurable
  have line : MeasurableSet {z : Point | z.2 ∈ uIoc (G.position z.1 a) (G.position z.1 b)} :=
    (measurableSet_lt ((m a).min (m b)) measurable_snd).inter
      (measurableSet_le measurable_snd ((m a).max (m b)))
  have off : MeasurableSet {z | high P d p z ≠ 1} :=
    (measurableSet_eq_fun (high_measurable P d p) measurable_const).compl
  have back := ((h.ordered_x a).monotone.measurable.comp c.measurable)
    ((show MeasurableSet (Icc 0 L) from measurableSet_Icc).inter
      ((A.interval false).measurableSet.union (A.interval true).measurableSet))
  exact (show MeasurableSet (rect L L) from measurableSet_Icc.prod measurableSet_Icc).inter
    (off.inter (line.inter back))

private theorem missed_path (h : TransversePair F G)
    (short : ∀ l, leafX F G a l ∈ Icc 0 L → |leafTime F G b l - leafTime F G a l| ≤ D)
    (l : ℝ) :
    alongLabel F volume ((missedStrip P d p F G A a b).indicator (fun _ => 1)) l ≤
      stepHistory P d p F G A a b l + ENNReal.ofReal D * leafFlux F G a b l := by
  let Q := missedStrip P d p F G A a b
  let x := leafX F G a l
  let I := uIoc (leafTime F G a l) (leafTime F G b l)
  have hit (u) (mem : (F.position u l,u) ∈ Q) :
      u ∈ I ∧ x ∈ Icc 0 L ∩ (A.run false ∪ A.run true) := by
    refine ⟨h.strip_time mem.2.2.1,?_⟩
    simpa only [F.label_position] using mem.2.2.2
  change (∫⁻ u, visitRate F Q l u) ≤ _
  by_cases on : x ∈ Icc 0 L
  · have sub : (visitRate F Q l).support ⊆ I := by
      intro u hu
      by_cases hz : (F.position u l,u) ∈ Q
      · exact (hit u hz).1
      exact False.elim (hu (by rw [visitRate,indicator_of_notMem hz,mul_zero]))
    rw [← setLIntegral_eq_of_support_subset sub,stepHistory]
    rw [indicator_of_mem on,rawFlight]
    let pred := (A.run false ∪ A.run true).indicator (fun _ => (1 : ℝ)) x
    let E := fun u => leafJac F G a l * bitError P d p pred (F.position u l,u)
    have charge (u) (hu : u ∈ I) : visitRate F Q l u ≤ E u + leafFlux F G a b l := by
      unfold visitRate
      by_cases hz : (F.position u l,u) ∈ Q
      · have val : high P d p (F.position u l,u) = 0 := by
          have off := hz.2.1
          unfold high highBit at off ⊢
          split_ifs at off ⊢ <;> first | rfl | exact (off rfl).elim
        have one : pred = 1 := indicator_of_mem (hit u hz).2.2 _
        rw [indicator_of_mem hz,mul_one]
        unfold E bitError
        rw [indicator_of_mem hz.1,val,one,zero_sub,abs_neg,abs_one,ENNReal.ofReal_one,mul_one]
        exact step_jacobian h.smooth (uIoc_subset_uIcc hu) left_mem_uIcc
      rw [indicator_of_notMem hz,mul_zero]
      exact zero_le
    apply (setLIntegral_mono' measurableSet_uIoc charge).trans
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,mul_comm _ (volume _)]
    refine add_le_add le_rfl (mul_le_mul_left ?_ _)
    rw [uIoc,Real.volume_Ioc,max_sub_min_eq_abs]
    exact ENNReal.ofReal_le_ofReal (short l on)
  have zero (u) : visitRate F Q l u = 0 := by
    have miss : (F.position u l,u) ∉ Q := fun mem => on (hit u mem).2.1
    rw [visitRate,indicator_of_notMem miss,mul_zero]
  simp only [zero,lintegral_zero,zero_le]

/-- Change back to physical area. The Jacobian changes within one
flight, so the flux allowance only needs the duration of one step. -/
theorem missed_area (h : TransversePair F G)
    (short : ∀ l, leafX F G a l ∈ Icc 0 L → |leafTime F G b l - leafTime F G a l| ≤ D) :
    volume (missedStrip P d p F G A a b) ≤
      (∫⁻ l, stepHistory P d p F G A a b l) + ENNReal.ofReal D * ∫⁻ l, leafFlux F G a b l := by
  let Q := missedStrip P d p F G A a b
  let g := Q.indicator (fun _ => (1 : ℝ≥0∞))
  have mq : MeasurableSet Q := measurable_missed h
  have mg : Measurable g := measurable_const.indicator mq
  calc
    _ = ∫⁻ z, g z := by rw [lintegral_indicator mq,setLIntegral_const,one_mul]
    _ = ∫⁻ t, ∫⁻ x, g (x,t) := by
      rw [Measure.volume_eq_prod,lintegral_prod_symm _ mg.aemeasurable]
    _ = ∫⁻ l, alongLabel F volume g l := (along_label h.smooth mg).2.symm
    _ ≤ ∫⁻ l, stepHistory P d p F G A a b l + ENNReal.ofReal D * leafFlux F G a b l :=
      lintegral_mono (missed_path h short)
    _ = _ := by
      have m : Measurable (fun l => ENNReal.ofReal D * leafFlux F G a b l) :=
        measurable_const.mul (h.leaf_flux_measurable a b)
      rw [lintegral_add_right _ m,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end SquarePacking.WastedSpace.SharpWaste.Gap
