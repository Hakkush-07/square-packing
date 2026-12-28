module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightStrip
import Mathlib.Tactic.Linarith

/-! # Allocating the two endpoint atoms at a shared observation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}

def entryMeasure (Q : Tube tile δ) (R : Work) (ν : Measure ℝ) :=
  ν.restrict (Ioc R.first R.last) +
    ENNReal.ofReal |Q.value R R.first| • Measure.dirac R.first

def exitMeasure (Q : Tube tile δ) (R : Work) :=
  ENNReal.ofReal |Q.value R R.last| • Measure.dirac R.last

theorem split_ends (Q : Tube tile δ) (R : Work) (ν : Measure ℝ) :
    entryMeasure Q R ν + exitMeasure Q R = Q.withEnds R ν := by
  rw [entryMeasure,exitMeasure,Tube.withEnds,add_assoc]

/-- The trace includes both endpoints. A step ending at the first
endpoint pays for entering. A step starting at the last endpoint
pays for leaving. This also works on a singleton work interval. -/
theorem trace_cuts (law : TimeMeasure (Q.value R) R.first R.last ν)
    {a b : ℝ} (ab : a ≤ b) :
    ENNReal.ofReal |trace Q R a - trace Q R b| ≤
      entryMeasure Q R ν (Ioc a b) + exitMeasure Q R (Ico a b) := by
  let I := Icc R.first R.last
  have step {t u : ℝ} (at' : a ≤ t) (tu : t ≤ u) (ub : u ≤ b)
      (ft : R.first ≤ t) (ul : u ≤ R.last) :
      ENNReal.ofReal |Q.value R t - Q.value R u| ≤
        ν.restrict (Ioc R.first R.last) (Ioc a b) := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    apply le_trans _ (measure_mono (subset_inter (Ioc_subset_Ioc at' ub)
      (Ioc_subset_Ioc ft ul)))
    rw [law _ _ ft tu ul,← Real.dist_eq,← edist_dist]
    exact eVariationOn.edist_le _ (left_mem_Icc.mpr tu) (right_mem_Icc.mpr tu)
  unfold trace entryMeasure exitMeasure
  simp only [add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases ha : a ∈ I
  · rw [indicator_of_mem ha]
    by_cases hb : b ∈ I
    · rw [indicator_of_mem hb]
      exact (step le_rfl ab le_rfl ha.1 hb.2).trans (le_self_add.trans le_self_add)
    have lb : R.last < b := lt_of_not_ge fun h => hb ⟨ha.1.trans ab,h⟩
    have m : R.last ∈ Ico a b := ⟨ha.2,lb⟩
    rw [indicator_of_notMem hb,sub_zero,indicator_of_mem m,Pi.one_apply,mul_one]
    have h : |Q.value R a| ≤ |Q.value R a - Q.value R R.last| + |Q.value R R.last| := by
      linarith [abs_sub_abs_le_abs_sub (Q.value R a) (Q.value R R.last)]
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add ((step le_rfl ha.2 lb.le ha.1 le_rfl).trans le_self_add) le_rfl
  rw [indicator_of_notMem ha]
  by_cases hb : b ∈ I
  · have af : a < R.first := lt_of_not_ge fun h => ha ⟨h,ab.trans hb.2⟩
    have m : R.first ∈ Ioc a b := ⟨af,hb.1⟩
    rw [indicator_of_mem hb,zero_sub,abs_neg,indicator_of_mem m,Pi.one_apply,mul_one]
    have h : |Q.value R b| ≤ |Q.value R R.first - Q.value R b| + |Q.value R R.first| := by
      linarith [abs_sub_abs_le_abs_sub (Q.value R b) (Q.value R R.first),
        abs_sub_comm (Q.value R b) (Q.value R R.first)]
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add (step af.le hb.1 le_rfl le_rfl hb.2) le_rfl).trans le_self_add
  rw [indicator_of_notMem hb]
  simp

end SquarePacking.WastedSpace.SharpWaste.Gap
