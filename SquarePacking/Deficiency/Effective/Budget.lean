module

public import SquarePacking.Deficiency.Effective.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A finite rate test for the perimeter budget

The cut points are selected by spent perimeter, not by angle. If the
budget is exhausted early, the final time interval can have zero cost.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Effective


/-- Progress is bounded on every segment whose endpoint lies below the
current budget ceiling. The rate may change at each ceiling. -/
theorem right_sum_of_nonneg {r u w : ℝ} {spent time : ℝ → ℝ} (ru : r ≤ u)
    (hw : 0 ≤ w) (start : 0 ≤ spent r) (cts : ContinuousOn spent (Icc r u))
    (_mono : MonotoneOn spent (Icc r u)) {n : ℕ} (rate : ℕ → ℝ)
    (pos : ∀ i < n, 0 < rate i)
    (localBound : ∀ i < n, ∀ a b, r ≤ a → a ≤ b → b ≤ u → spent b ≤ (i + 1 : ℝ) * w →
      rate i * (time b - time a) ≤ spent b - spent a)
    (finish : spent u ≤ (n : ℝ) * w) (hn : 0 < n) :
    time u - time r ≤ ∑ i ∈ Finset.range n, w / rate i := by
  have aux (j : ℕ) (hj : 0 < j) (jn : j ≤ n) (b : ℝ) (rb : r ≤ b) (bu : b ≤ u)
      (cost : spent b ≤ (j : ℝ) * w) :
      time b - time r ≤ ∑ i ∈ Finset.range j, w / rate i := by
    induction j generalizing b with
    | zero => omega
    | succ j ih =>
      rw [Finset.sum_range_succ]
      rw [Nat.cast_succ] at cost
      have jlt : j < n := by omega
      have hp := pos j jlt
      have tail (a : ℝ) (ra : r ≤ a) (ab : a ≤ b) (ha : (j : ℝ) * w ≤ spent a) :
          time b - time a ≤ w / rate j := by
        rw [le_div_iff₀ hp, mul_comm]
        exact (localBound j jlt a b ra ab bu cost).trans (by linarith)
      by_cases early : (j : ℝ) * w ≤ spent r
      · exact (tail r le_rfl rb early).trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun i hi => div_nonneg hw
            (pos i ((Finset.mem_range.mp hi).trans jlt)).le))
      have h0 := le_of_not_ge early
      have jpos : 0 < j := by
        by_contra! z
        have : j = 0 := by omega
        simp [this, start] at early
      by_cases h : (j : ℝ) * w ≤ spent b
      · obtain ⟨a, ⟨ra, ab⟩, ha⟩ :=
          intermediate_value_Icc rb (cts.mono (Icc_subset_Icc le_rfl bu)) ⟨h0, h⟩
        have first := ih jpos jlt.le a ra (ab.trans bu) ha.le
        linarith [tail a ra ab ha.ge]
      · exact (ih jpos jlt.le b rb bu (le_of_not_ge h)).trans
          (le_add_of_nonneg_right (div_nonneg hw hp.le))
  exact aux n hn le_rfl u ru le_rfl finish

/-- Original zero-start version for grid deficiency. -/
theorem right_sum {r u w : ℝ} {spent time : ℝ → ℝ} (ru : r ≤ u)
    (hw : 0 ≤ w) (start : spent r = 0) (cts : ContinuousOn spent (Icc r u))
    (mono : MonotoneOn spent (Icc r u)) {n : ℕ} (rate : ℕ → ℝ)
    (pos : ∀ i < n, 0 < rate i)
    (localBound : ∀ i < n, ∀ a b, r ≤ a → a ≤ b → b ≤ u → spent b ≤ (i + 1 : ℝ) * w →
      rate i * (time b - time a) ≤ spent b - spent a)
    (finish : spent u ≤ (n : ℝ) * w) (hn : 0 < n) :
    time u - time r ≤ ∑ i ∈ Finset.range n, w / rate i :=
  right_sum_of_nonneg ru hw start.ge cts mono rate pos localBound finish hn

end SquarePacking.Deficiency.Effective
