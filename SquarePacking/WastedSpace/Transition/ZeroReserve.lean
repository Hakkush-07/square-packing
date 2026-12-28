module

public import SquarePacking.WastedSpace.Transition.ProtectedCharge
import Mathlib.Tactic.Linarith

/-! # Local vanishing removes the entire variation reserve, including the ends -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging Gap
open scoped Topology

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}

private theorem zero_interval {a b : ℝ} (law : TimeMeasure (Q.value R) R.first R.last ν)
    (la : R.first ≤ a) (ab : a ≤ b) (br : b ≤ R.last)
    (zero : ∀ t ∈ Icc a b, Q.value R t = 0) : ν (Ioc a b) = 0 := by
  have eq : EqOn (Q.value R) (fun _ => 0) (Icc a b) := fun x hx => zero x hx
  rw [law a b la ab br,eVariationOn.congr eq]
  have mono : Monotone (fun _ : ℝ => (0 : ℝ)) := fun _ _ _ => le_rfl
  have val := (mono.monotoneOn (Icc a b)).eVariationOn_eq (left_mem_Icc.mpr ab)
    (right_mem_Icc.mpr ab)
  simpa using val

theorem reserve_zero {A : Set Point} (ma : IsClosed A)
    (law : TimeMeasure (Q.value R) R.first R.last ν)
    (zero : ∀ t ∈ covered Q R A, ∀ s ∈ Icc R.first R.last,
      |s - t| ≤ 1 / 2 → Q.value R s = 0) :
    Gap.reserve Q R ν A = 0 := by
  let Y := covered Q R A
  have compact : IsCompact Y :=
    isCompact_Icc.of_isClosed_subset (covered_closed ma) (fun _ h => h.1)
  have small (t) (ht : t ∈ Y) :
      ∃ I ∈ 𝓝[Y] t, Q.withEnds R ν I = 0 := by
    let I := Ioo (t - 1 / 2) (t + 1 / 2)
    refine ⟨I,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    let a := max R.first (t - 1 / 2)
    let b := min R.last (t + 1 / 2)
    have at' : a ≤ t := max_le ht.1.1 (by linarith)
    have tb : t ≤ b := le_min ht.1.2 (by linarith)
    have safe := zero_interval law (le_max_left ..) (at'.trans tb) (min_le_left ..)
      (fun s hs => zero t ht _ ⟨(le_max_left ..).trans hs.1,hs.2.trans (min_le_left ..)⟩
        (abs_le.mpr (by
          constructor <;> linarith [(le_max_right ..).trans hs.1,hs.2.trans (min_le_right ..)])))
    have inside : I ∩ Ioc R.first R.last ⊆ Ioc a b := fun _ h =>
      ⟨max_lt h.2.1 h.1.1,le_min h.2.2 h.1.2.le⟩
    have term (x : ℝ) (hx : x ∈ Icc R.first R.last) :
        ENNReal.ofReal |Q.value R x| * Measure.dirac x I = 0 := by
      by_cases h : x ∈ I
      · rw [zero t ht x hx (abs_le.mpr (by constructor <;> linarith [h.1,h.2]))]
        simp
      rw [Measure.dirac_apply' _ measurableSet_Ioo,indicator_of_notMem h,mul_zero]
    have lr := ht.1.1.trans ht.1.2
    rw [Tube.withEnds,add_apply,add_apply,
      Measure.restrict_apply measurableSet_Ioo,measure_mono_null inside safe,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      term _ (left_mem_Icc.mpr lr),term _ (right_mem_Icc.mpr lr),zero_add,zero_add]
  exact mul_eq_zero_of_right _ (compact.measure_zero_of_nhdsWithin small)

end SquarePacking.WastedSpace.Transition
