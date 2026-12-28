module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting failed observations on a translated grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- The indices whose starting point is excluded. A negative step
lets the starting points run downwards through the band. -/
def markedBlocks (I : Finset ℕ) (q : ℝ) (U : Set ℝ) (z : ℝ) : Finset ℕ := by
  classical
  exact I.filter fun i => z + i * q ∈ U

theorem mem_markedBlocks {I : Finset ℕ} {q z : ℝ} {U : Set ℝ} {i : ℕ} :
    i ∈ markedBlocks I q U z ↔ i ∈ I ∧ z + i * q ∈ U := by
  classical
  exact Finset.mem_filter

/-- A full period of shifts tests disjoint intervals of starting points.
In particular there is no factor for the number of blocks. -/
theorem shift_count (I : Finset ℕ) (q a : ℝ) {U : Set ℝ}
    (mu : MeasurableSet U) (fu : volume U ≠ ∞) :
    let J := Ioc a (a + |q|)
    let N := fun z => ((markedBlocks I q U z).card : ℝ)
    IntegrableOn N J ∧ (∫ z in J, N z) ≤ volume.real U := by
  classical
  intro J N
  let g := U.indicator (fun _ => (1 : ℝ))
  have ig : Integrable g := (integrableOn_const fu).integrable_indicator mu
  let T := fun i : ℕ => Ioc (a + i * q) (a + |q| + i * q)
  have apart : (I : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x xi xj
    have large : 1 ≤ |(i : ℝ) - j| := by
      rcases ne.lt_or_gt with h|h
      · have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [neg_le_abs ((i : ℝ) - j)]
      have hj : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ) - j)]
    have small : |((i : ℝ) - j) * q| < |q| := by
      rw [sub_mul,abs_lt]
      constructor <;> linarith [xi.1,xi.2,xj.1,xj.2]
    rw [abs_mul] at small
    exact small.not_ge (le_mul_of_one_le_left (abs_nonneg _) large)
  have eq (z) : N z = ∑ i ∈ I, g (z + i * q) := by
    simp [N,markedBlocks,g,indicator,← Finset.sum_boole]
  have int (i : ℕ) : IntegrableOn (fun z => g (z + i * q)) J := by
    apply (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      ((measurable_const.indicator mu).comp
        (measurable_id'.add_const _)).aestronglyMeasurable
    exact ae_of_all _ fun z => by by_cases h : z + i * q ∈ U <;> simp [h]
  simp_rw [show N = _ from funext eq]
  refine ⟨integrable_finsetSum I (fun i _ => int i),?_⟩
  have change (i : ℕ) (_ : i ∈ I) :
      (∫ z in J, g (z + i * q)) = ∫ x in T i, g x := by
    have h := intervalIntegral.integral_comp_add_right g (a := a) (b := a + |q|) (i * q)
    rw [intervalIntegral.integral_of_le (by linarith [abs_nonneg q] : a ≤ a + |q|),
      intervalIntegral.integral_of_le (by linarith [abs_nonneg q] :
        a + i * q ≤ a + |q| + i * q)] at h
    exact h
  rw [integral_finsetSum I (fun i _ => int i),Finset.sum_congr rfl change,
    ← integral_biUnion_finset I (s := T) (fun _ _ => measurableSet_Ioc) apart
      (fun _ _ => ig.integrableOn)]
  have total : (∫ x, g x) = volume.real U := by
    unfold g
    rw [integral_indicator mu,setIntegral_const,smul_eq_mul,mul_one]
  rw [← total]
  exact setIntegral_le_integral ig
    (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
