module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FirstEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Predicting high turns from the first observed visit -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {n : ℕ} {I : ℕ → Set ℝ} {t : ℕ → ℝ → ℝ}

/-- Count the signed physical ticks from first entry up to the end
of the block. In particular, entry on the last observation costs zero. -/
def visitTurns (I : ℕ → Set ℝ) (t : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, t j x * (visited I j).indicator (fun _ => (1 : ℝ)) x

theorem visitTurns_measurable (mi : ∀ j, MeasurableSet (I j)) (mt : ∀ j, Measurable (t j))
    (n : ℕ) : Measurable (visitTurns I t n) := by
  have mv (j) : MeasurableSet (visited I j) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => mi k
  exact Finset.measurable_fun_sum _ fun j _ => (mt j).mul (measurable_const.indicator (mv j))

/-- The raw and predicted sums agree unless a point is deleted. The
union of all deletions pays at most one whole block per affected point. -/
theorem visit_error (mi : ∀ j, MeasurableSet (I j))
    {X : Set ℝ} (mx : MeasurableSet X) {C : ℝ}
    (budget : ∀ x ∈ X, (∑ j ∈ Finset.range n, |t j x|) ≤ C)
    {f : ℝ → ℝ} :
    (∫⁻ x in X, ENNReal.ofReal |f x - visitTurns I t n x|) ≤
      (∫⁻ x in X, ENNReal.ofReal |f x -
        ∑ j ∈ Finset.range n, t j x * (I j).indicator (fun _ => (1 : ℝ)) x|) +
      ENNReal.ofReal C * ∑ j ∈ Finset.range n, volume (deletions I j) := by
  let D := changes (deletions I) n
  have md : MeasurableSet D :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (mi j).diff (mi (j+1))
  let T := fun x => ∑ j ∈ Finset.range n, t j x * (I j).indicator (fun _ => (1 : ℝ)) x
  have delta (x) (hx : x ∈ X) :
      ENNReal.ofReal |T x - visitTurns I t n x| ≤ D.indicator (fun _ => ENNReal.ofReal C) x := by
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      apply ENNReal.ofReal_le_ofReal
      unfold T visitTurns
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (budget x hx))
      intro j _
      by_cases a : x ∈ I j <;> by_cases b : x ∈ visited I j <;> simp [a,b]
    have same : T x = visitTurns I t n x := by
      apply Finset.sum_congr rfl
      intro j hj
      have iff : x ∈ visited I j ↔ x ∈ I j := by
        constructor
        · intro hit
          obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hit
          exact survives I h hk (Finset.mem_range.mp hj).le hx
        exact fun hit => mem_iUnion₂.mpr ⟨j,le_rfl,hit⟩
      by_cases a : x ∈ I j
      · rw [indicator_of_mem a,indicator_of_mem (iff.mpr a)]
      rw [indicator_of_notMem a,indicator_of_notMem (mt iff.mp a)]
    simp [same]
  have mass : (∫⁻ x in X, D.indicator (fun _ => ENNReal.ofReal C) x) ≤
      ENNReal.ofReal C * ∑ j ∈ Finset.range n, volume (deletions I j) := by
    apply (setLIntegral_le_lintegral _ _).trans
    rw [lintegral_indicator md,setLIntegral_const]
    exact mul_le_mul_right (measure_biUnion_finset_le _ _) _
  apply le_trans _ (add_le_add le_rfl mass)
  rw [← lintegral_add_right _ (measurable_const.indicator md)]
  apply setLIntegral_mono' mx
  intro x hx
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le (f x) (T x) _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (delta _ hx)))

/-- Once the first tick is known, replacing each signed duration
by m costs at most the sum of the tick errors. -/
theorem visit_clock {x m : ℝ} {s : ℕ} (h : First I x s) (hs : s ≤ n) :
    |visitTurns I t n x - (n - (s : ℝ)) * m| ≤ ∑ j ∈ Finset.range n, |t j x - m| := by
  have count : (∑ j ∈ Finset.range n, m * (visited I j).indicator (fun _ => (1 : ℝ)) x) =
      (n - (s : ℝ)) * m := by
    have iff (j) : x ∈ visited I j ↔ s ≤ j := by
      constructor
      · intro hit
        obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hit
        exact le_trans (le_of_not_gt fun lt => h.2 k lt hx) hk
      exact fun sj => mem_iUnion₂.mpr ⟨s,sj,h.1⟩
    have idx : (Finset.range n).filter (s ≤ ·) = Finset.Ico s n := by
      ext j
      simp [and_comm]
    simp only [indicator,iff,mul_ite,mul_one,mul_zero,← Finset.sum_filter,idx,Finset.sum_const,
      Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hs]
  rw [← count,visitTurns,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ => by by_cases a : x ∈ visited I j <;> simp [a]

end SquarePacking.WastedSpace.SharpWaste.Gap
