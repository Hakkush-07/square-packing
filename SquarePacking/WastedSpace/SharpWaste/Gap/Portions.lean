module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightRegion
import Mathlib.Tactic.Linarith

/-! # Variation on selected sections of the original windows

Each transverse section is charged at most once. In particular a collection
of discarded slabs may be grouped before applying the finite difference
bound, even if the original comparison profile has nonzero end values.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A : Set Point} {Y : Set ℝ}

/-- The transverse weight fits inside every working section. -/
theorem mass_fits (basic : Q.Basic) {t : ℝ} (ht : t ∈ Icc Q.l Q.r) :
    Q.M ≤ Q.width t := by
  apply le_trans _ (basic.room t ht)
  have cmp := setIntegral_mono_on (μ := volume) basic.weight.cont.integrableOn_Icc
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne) measurableSet_Icc
    (fun x hx => (basic.weight.bound x hx).2)
  rw [basic.weight.mass,setIntegral_const,volume_real_Icc,sub_zero,
    max_eq_left (by linarith [basic.wide]),smul_eq_mul,mul_one] at cmp
  exact cmp

/-- Include both end atoms. No new jumps are created at the boundary of Y. -/
theorem portion_mass (ma : MeasurableSet A) (my : MeasurableSet Y)
    (wide : ∀ t ∈ Y, Q.M ≤ Q.width t)
    (inside : ∀ t ∈ Y, ∀ z ∈ strip Q t, Q.d.physical (z, t) ∈ A) :
    ENNReal.ofReal Q.M * Q.withEnds R ν Y ≤ Q.physicalMass R ν A := by
  have ms : MeasurableSet Q.strip :=
    (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_fst))
  have mm : Measurable (fun p : Point => Q.d.physical p.swap) :=
    Q.d.physical.continuous.measurable.comp measurable_swap
  have mz := ma.preimage mm
  rw [Tube.physicalMass,Measure.map_apply mm ma,Measure.restrict_apply mz,
    Measure.prod_apply (mz.inter ms),← setLIntegral_const,← lintegral_indicator my]
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ Y
  · rw [indicator_of_mem ht]
    have width : volume (strip Q t) = ENNReal.ofReal (Q.width t) := volume_Ioo
    apply (ENNReal.ofReal_le_ofReal (wide t ht)).trans
    rw [← width]
    exact measure_mono (fun z hz => ⟨inside t ht z hz,hz⟩)
  rw [indicator_of_notMem ht]
  exact bot_le

/-- On disjoint time intervals of a single window, a sum of variation
charges is exactly the mass of their union before adding the endpoints. -/
theorem portion_intervals {β : Type*} (S : Finset β) (a b : β → ℝ)
    (law : TimeMeasure (Q.value R) R.first R.last ν)
    (keep : ∀ i ∈ S, R.first ≤ a i ∧ a i ≤ b i ∧ b i ≤ R.last)
    (apart : (↑S : Set β).PairwiseDisjoint (fun i => Ioc (a i) (b i)))
    (sub : ∀ i ∈ S, Ioc (a i) (b i) ⊆ Y) (my : MeasurableSet Y) :
    (∑ i ∈ S, variation Q.M (Q.value R) (a i) (b i)) ≤
      ENNReal.ofReal Q.M * Q.withEnds R ν Y := by
  unfold variation
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  calc
    _ = ∑ i ∈ S, ν (Ioc (a i) (b i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha,hab,hb⟩ := keep i hi
      exact (law _ _ ha hab hb).symm
    _ = ν (⋃ i ∈ S, Ioc (a i) (b i)) :=
      (measure_biUnion_finset apart (fun i _ => measurableSet_Ioc)).symm
    _ ≤ ν (Y ∩ Ioc R.first R.last) := by
      apply measure_mono
      refine iUnion₂_subset fun i hi t ht => ⟨sub i hi ht,?_⟩
      obtain ⟨ha,_,hb⟩ := keep i hi
      exact ⟨ha.trans_lt ht.1,ht.2.trans hb⟩
    _ ≤ _ := by
      rw [Tube.withEnds,add_apply,Measure.restrict_apply my]
      exact le_add_right le_rfl

variable {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {flag : α → Bool} {μ : α → Measure ℝ} {d : TransportDirection}
    {s C w : ℝ} {v : Point → ℝ} {F : TransverseFlow v s} {G : Point → ℝ}

/-- Control all selected sections by one localization estimate. A single
defect is paid even for a union of many disjoint intervals in each tube. -/
theorem Localizes.portions
    (loc : Localizes d F G (movingMeasure T U flag μ d) C)
    {cap floor : ℝ≥0∞} (pw : 0 < w) (size : movingMeasure T U flag μ d univ ≤ cap)
    (lower : floor ≤ ∫⁻ z, flightError d F w G z ∂flightMeasure F w)
    (ma : MeasurableSet A) (base : ℝ) (Y : α → Set ℝ)
    (region : ∀ i ∈ shortSet T flag d, MeasurableSet (Y i) ∧
      ∀ t ∈ Y i, (T i).M ≤ (T i).width t ∧
        ∀ z ∈ strip (T i) t, (T i).d.physical (z, t) ∈ A) :
    ENNReal.ofReal w * (∑ i ∈ shortSet T flag d,
      ENNReal.ofReal (T i).M * (T i).withEnds (U i) (μ i) (Y i)) ≤
      2 * (∫⁻ z in Metric.cthickening w A, ENNReal.ofReal |G z - base|) +
        (ENNReal.ofReal w * cap - floor) := by
  have test := (loc.2.2 w).2
  rw [abs_of_pos pw] at test
  have total := (mul_le_mul_right size (ENNReal.ofReal w)).trans
    ((le_add_tsub ..).trans (add_le_add lower le_rfl))
  apply le_trans _ (test _ total A ma base)
  rw [← short_mass]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨my,here⟩ := region i hi
  exact portion_mass ma my (fun t ht => (here t ht).1) (fun t ht => (here t ht).2)

end SquarePacking.WastedSpace.SharpWaste.Gap
