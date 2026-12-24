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
theorem right_sum {r u w : ℝ} {spent time : ℝ → ℝ} (ru : r ≤ u)
    (hw : 0 ≤ w) (start : spent r = 0) (cts : ContinuousOn spent (Icc r u))
    (mono : MonotoneOn spent (Icc r u)) {n : ℕ} (rate : ℕ → ℝ)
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
      by_cases h : (j : ℝ) * w ≤ spent b
      · have h0 : spent r ≤ (j : ℝ) * w := start.trans_le (by positivity)
        obtain ⟨a, ⟨ra, ab⟩, ha⟩ :=
          intermediate_value_Icc rb (cts.mono (Icc_subset_Icc le_rfl bu)) ⟨h0, h⟩
        by_cases hj' : j = 0
        · subst j
          simpa using tail r le_rfl rb (by simp [start])
        have first := ih (by omega) (by omega) a ra (ab.trans bu) ha.le
        linarith [tail a ra ab ha.ge]
      · have h0 := mono (show r ∈ Icc r u from ⟨le_rfl, ru⟩) ⟨rb, bu⟩ rb
        have jpos : 0 < j := by
          by_contra! z
          have : j = 0 := by omega
          simp [this] at h
          linarith
        exact (ih jpos (by omega) b rb bu (le_of_not_ge h)).trans
          (le_add_of_nonneg_right (div_nonneg hw hp.le))
  exact aux n hn le_rfl u ru le_rfl finish

end SquarePacking.Deficiency.Effective
