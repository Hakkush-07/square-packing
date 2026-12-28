module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single budget for missing observations and integer shifts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Lengths are in units of w. A missing strip, regardless of its
duration, is one step with no observed integer. -/
structure Step (ε : ℝ) where
  gain : ℝ
  drop : ℝ
  error : ℝ
  turn : Option ℤ
  positive : 0 ≤ gain
  deleted : 0 ≤ drop
  tolerance : 0 ≤ error
  phase : ∀ n, turn = some n → |gain - drop - (ε + n)| ≤ error

namespace Step

variable {ε : ℝ} (s : Step ε)

def duration : ℝ := if s.turn.isSome then ε else 0

/-- Gaps and negative jumps pay their gains. Nonnegative steps pay
their deletions and all positive integer translates. -/
def cost : ℝ :=
  match s.turn with
  | none => s.gain
  | some n => if n < 0 then s.gain else s.drop + n

def reset : Prop := ∃ n : ℤ, s.turn = some n ∧ n ≠ 0

theorem nonneg : 0 ≤ s.cost := by
  unfold cost
  split
  · exact s.positive
  · split
    · exact s.positive
    · exact add_nonneg s.deleted (by exact_mod_cast (not_lt.mp ‹¬ _›))

/-- An arbitrarily large downward jump costs only one missing
fine increment. Its size is charged to deletions, never to gains. -/
theorem charge (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) :
    s.cost + s.duration ≤ s.gain + 2 * ε * s.drop + 2 * s.error := by
  have pay := mul_nonneg pe s.deleted
  have tol := s.tolerance
  unfold cost duration
  cases h : s.turn with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; linarith
  | some n =>
    obtain ⟨l,u⟩ := abs_le.mp (s.phase n h)
    simp only [Option.isSome_some, ite_true]
    split
    next neg =>
      have one : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have d : 1 / 2 ≤ s.drop + s.error := by linarith [s.positive]
      linarith [mul_le_mul_of_nonneg_left d pe, mul_le_mul_of_nonneg_right small tol]
    next => linarith

theorem reset_cost (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) (h : s.reset) :
    1 / 2 ≤ s.gain + s.drop + s.error := by
  obtain ⟨n,hn,nz⟩ := h
  obtain ⟨l,u⟩ := abs_le.mp (s.phase n hn)
  rcases lt_or_gt_of_ne nz with a|a
  · have one : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [s.positive]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith [s.deleted]

theorem gain_le (pe : 0 ≤ ε) : s.gain ≤ s.duration + s.cost + s.error := by
  unfold duration cost
  cases h : s.turn with
  | none => simp [s.tolerance]
  | some n =>
    simp only [Option.isSome_some, ite_true]
    split
    next hn =>
      linarith [s.tolerance]
    next => linarith [(abs_le.mp (s.phase n h)).2]

end Step

variable {ι : Type*} {ε : ℝ} (S : Finset ι) (s : ι → Step ε)

/-- Equation (17) with no dependence on the number of fine observations.
The clock omits all missing strips. -/
theorem sampled_budget (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) {T η : ℝ}
    (gains : ∑ i ∈ S, (s i).gain ≤ T + η)
    (drops : ∑ i ∈ S, (s i).drop ≤ T + η)
    (time : T - η ≤ ∑ i ∈ S, (s i).duration)
    (errors : ∑ i ∈ S, (s i).error ≤ η) :
    ∑ i ∈ S, (s i).cost ≤ 2 * ε * (T + η) + 4 * η := by
  have h := Finset.sum_le_sum (s := S) fun i _ => (s i).charge pe small
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left drops (show 0 ≤ 2 * ε by positivity)]

theorem count_resets (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) (A : Finset ι) (sub : A ⊆ S)
    (jumps : ∀ i ∈ A, (s i).reset) :
    (A.card : ℝ) ≤ 2 * ((∑ i ∈ S, (s i).gain) + (∑ i ∈ S, (s i).drop) +
      ∑ i ∈ S, (s i).error) := by
  have h := (Finset.sum_le_sum (s := A) fun i hi =>
    (s i).reset_cost pe small (jumps i hi)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
      add_nonneg (add_nonneg (s i).positive (s i).deleted) (s i).tolerance)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  linarith

/-- In particular this applies to every contiguous part of a growth
block with the same error allowance for all its subintervals. -/
theorem growth_time (A : Finset ι) (sub : A ⊆ S) (g : ∀ i ∈ A, (s i).turn = some 0) :
    |(∑ i ∈ A, (s i).gain) - A.card * ε| ≤ ∑ i ∈ S, ((s i).cost + (s i).error) := by
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans (b := ∑ i ∈ A, ((s i).cost + (s i).error)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
      add_nonneg (s i).nonneg (s i).tolerance)
  apply Finset.sum_le_sum
  intro i hi
  have h := abs_le.mp ((s i).phase 0 (g i hi))
  simp only [Step.cost,g i hi,Int.cast_zero,add_zero,lt_self_iff_false,ite_false] at h ⊢
  rw [abs_le]
  constructor <;> linarith [(s i).deleted]

end SquarePacking.WastedSpace.SharpWaste.Gap
