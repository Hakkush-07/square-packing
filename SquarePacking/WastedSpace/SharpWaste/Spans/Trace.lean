module

public import SquarePacking.WastedSpace.SharpWaste.Charging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A restarted profile between two arbitrary times

Take the trace to be zero off its work interval. The measure
from the common budget pays for the interior and both cuts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}

def trace (Q : Tube tile δ velField reading) (R : Work) :=
  (Icc R.first R.last).indicator (Q.value R)

private theorem between (law : TimeMeasure (Q.value R) R.first R.last ν)
    {a b : ℝ} (la : R.first ≤ a) (ab : a ≤ b) (br : b ≤ R.last) :
    ENNReal.ofReal |Q.value R a - Q.value R b| ≤
      ν.restrict (Ioc R.first R.last) (Icc a b) := by
  rw [Measure.restrict_apply measurableSet_Icc]
  apply le_trans _ (measure_mono (show Ioc a b ⊆ Icc a b ∩ Ioc R.first R.last from
    fun _ h => ⟨⟨h.1.le,h.2⟩,la.trans_lt h.1,h.2.trans br⟩))
  rw [law a b la ab br,← Real.dist_eq,← edist_dist]
  exact eVariationOn.edist_le _ (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)

private theorem ordered (law : TimeMeasure (Q.value R) R.first R.last ν)
    {t s : ℝ} (ts : t ≤ s) :
    ENNReal.ofReal |trace Q R t - trace Q R s| ≤
      Q.withEnds R ν (Icc t s ∩ Icc R.first R.last) := by
  let I := Icc R.first R.last
  let J := Icc t s ∩ I
  let m := ν.restrict (Ioc R.first R.last)
  have step {a b : ℝ} (aI : a ∈ I) (bI : b ∈ I)
      (ta : t ≤ a) (ab : a ≤ b) (bs : b ≤ s) :
      ENNReal.ofReal |Q.value R a - Q.value R b| ≤ m J :=
    (between law aI.1 ab bI.2).trans (measure_mono (subset_inter
      (Icc_subset_Icc ta bs) (Icc_subset_Icc aI.1 bI.2)))
  unfold trace Tube.withEnds
  simp only [add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]
    by_cases hs : s ∈ I
    · rw [indicator_of_mem hs]
      exact (step ht hs le_rfl ts le_rfl).trans le_self_add
    rw [indicator_of_notMem hs,sub_zero]
    have rs : R.last ≤ s := le_of_not_ge fun h => hs ⟨ht.1.trans ts,h⟩
    have rI : R.last ∈ I := right_mem_Icc.mpr (ht.1.trans ht.2)
    have rJ : R.last ∈ J := ⟨⟨ht.2,rs⟩,rI⟩
    rw [indicator_of_mem rJ,Pi.one_apply,mul_one]
    have b := step ht rI le_rfl ht.2 rs
    have h : |Q.value R t| ≤ |Q.value R t - Q.value R R.last| + |Q.value R R.last| := by
      linarith [abs_sub_abs_le_abs_sub (Q.value R t) (Q.value R R.last)]
    exact (ENNReal.ofReal_le_ofReal h).trans (by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add b le_add_self)
  rw [indicator_of_notMem ht]
  by_cases hs : s ∈ I
  · rw [indicator_of_mem hs,zero_sub,abs_neg]
    have tl : t ≤ R.first := le_of_not_ge fun h => ht ⟨h,ts.trans hs.2⟩
    have lI : R.first ∈ I := left_mem_Icc.mpr (hs.1.trans hs.2)
    have lJ : R.first ∈ J := ⟨⟨tl,hs.1⟩,lI⟩
    rw [indicator_of_mem lJ,Pi.one_apply,mul_one]
    have b := step lI hs tl hs.1 le_rfl
    have h : |Q.value R s| ≤ |Q.value R R.first - Q.value R s| + |Q.value R R.first| := by
      linarith [abs_sub_abs_le_abs_sub (Q.value R s) (Q.value R R.first),
        abs_sub_comm (Q.value R s) (Q.value R R.first)]
    exact (ENNReal.ofReal_le_ofReal h).trans (by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add b le_self_add)
  rw [indicator_of_notMem hs]
  simp

theorem trace_change (law : TimeMeasure (Q.value R) R.first R.last ν) (t s : ℝ) :
    ENNReal.ofReal |trace Q R t - trace Q R s| ≤
      Q.withEnds R ν (uIcc t s ∩ Icc R.first R.last) := by
  rcases le_total t s with h | h
  · rw [uIcc_of_le h]
    exact ordered law h
  rw [abs_sub_comm,uIcc_of_ge h]
  exact ordered law h

end SquarePacking.WastedSpace.SharpWaste.Spans
