module

public import SquarePacking.WastedSpace.Transition.Trim
import Mathlib.Tactic.Linarith

/-! # Transfer of the cutoff to sections and physical comparison fields -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging

variable {ι α : Type} {tile : ι → UnitSquare} {δ μ K Z : ℝ}
    {T : α → Tube tile δ} {U : α → Work} {long : α → Bool}
    {d : TransportDirection} [Fintype α]

omit [Fintype α] in
theorem trimmed_trace (nm : 0 ≤ μ) {i : α} (hi : long i = false) (t : ℝ) :
    trace (trimmed T long μ i) (U i) t = cut μ (trace (T i) (U i) t) := by
  by_cases ht : t ∈ Icc (U i).first (U i).last
  · simp only [trace,indicator_of_mem ht,trimmed,trim_value,hi,Bool.false_eq_true,↓reduceIte]
  simp only [trace, indicator_of_notMem ht, cut, max_eq_right (sub_nonpos.mpr nm)]

theorem trimmed_pieces (nm : 0 ≤ μ) (p : Pieces (shortSet T long d) T U d K) :
    Pieces (shortSet (trimmed T long μ) long d) (trimmed T long μ) U d K := by
  refine ⟨p.width,p.parallel,p.axis,?_⟩
  intro i hi
  have h := p.data i hi
  have eq := (mem_short.mp hi).2
  refine ⟨h.order,h.flow,?_,?_,h.time⟩
  · have f : (trimmed T long μ i).value (U i) = fun t => cut μ ((T i).value (U i) t) := by
      ext t
      simp only [trimmed,trim_value,eq,Bool.false_eq_true,↓reduceIte]
    rw [f]
    exact (h.cont.sub continuous_const).max continuous_const
  intro t
  rw [trimmed_trace nm eq]
  have b := h.cap t
  exact ⟨le_max_right ..,max_le ((sub_le_self _ nm).trans b.2) (b.1.trans b.2)⟩

theorem trimmed_sections (nm : 0 ≤ μ) (p : Pieces (shortSet T long d) T U d K)
    (h : SectionBound (shortSet T long d) T U Z) :
    SectionBound (shortSet (trimmed T long μ) long d) (trimmed T long μ) U Z := by
  intro t
  apply le_trans _ (h t)
  apply Finset.sum_le_sum
  intro i hi
  have a := p.data i hi
  unfold sectionSignal
  rw [trimmed_trace nm (mem_short.mp hi).2]
  by_cases ht : t ∈ Icc (U i).first (U i).last
  · have width : 0 ≤ (T i).width t :=
      sub_nonneg.mpr (((T i).F.strictMono_position t) (p.width i hi)).le
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ nm) (a.cap t).1) width
  simp only [trace,indicator_of_notMem ht,cut,max_eq_right (sub_nonpos.mpr nm),mul_zero,le_refl]

theorem trimmed_field (nm : 0 ≤ μ) (p : Pieces (shortSet T long d) T U d K)
    (z : Point) :
    comparisonField (trimmed T long μ) U long d z.2 z.1 =
      cut μ (comparisonField T U long d z.2 z.1) := by
  have good := trimmed_pieces nm p
  by_cases hit : ∃ i ∈ shortSet T long d, z.2 ∈ Icc (U i).first (U i).last ∧
      z.1 ∈ strip (T i) z.2
  · obtain ⟨i,hi,ht,hx⟩ := hit
    unfold comparisonField
    rw [good.value_eq hi (z := z) ht hx,p.value_eq hi (z := z) ht hx]
    simp only [trimmed,trim_value,(mem_short.mp hi).2,Bool.false_eq_true,↓reduceIte]
  have a : comparisonField T U long d z.2 z.1 = 0 :=
    by_contra fun n => hit (active_strip (z := z) n)
  have b : comparisonField (trimmed T long μ) U long d z.2 z.1 = 0 :=
    by_contra fun n => hit (active_strip (T := trimmed T long μ) (z := z) n)
  rw [a,b,cut,max_eq_right (sub_nonpos.mpr nm)]

end SquarePacking.WastedSpace.Transition
