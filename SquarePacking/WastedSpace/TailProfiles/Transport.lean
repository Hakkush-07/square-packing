module

public import SquarePacking.WastedSpace.TailProfiles.Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Summing the transport factors at separated scales -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

variable {S : Finset ℝ}

def factor (r s : ℝ) := min (r / s) (s / r)

theorem factor_nonneg {s r : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ factor r s := le_min (div_nonneg hr hs) (div_nonneg hs hr)

/-- The weight at a fixed point decays geometrically on either side of its inclination. -/
theorem factor_sum (sep : Separated S) (pos : ∀ s ∈ S, 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    ∑ s ∈ S, factor r s ≤ 20 := by
  rcases hr.eq_or_lt with h | rp
  · simp [factor, ← h]
  have lo : ∑ s ∈ S, (if s ≤ r then s / r else 0) ≤ 10 * 1 := by
    rw [← Finset.sum_filter]
    apply geometric (sep.subset (Finset.filter_subset ..)) zero_le_one
      (fun _ hs => (div_le_one rp).mpr (Finset.mem_filter.mp hs).2)
    intro a ha b _ h
    have ap := pos a (Finset.mem_filter.mp ha).1
    left
    field_simp
    linarith
  have hi : ∑ s ∈ S, (if s ≤ r then 0 else r / s) ≤ 10 * 1 := by
    have eq (s : ℝ) : (if s ≤ r then 0 else r / s) = if ¬s ≤ r then r / s else 0 := by
      by_cases h : s ≤ r <;> simp only [h, not_true, not_false_eq_true, ↓reduceIte]
    simp_rw [eq]
    rw [← Finset.sum_filter]
    apply geometric (sep.subset (Finset.filter_subset ..)) zero_le_one
      (fun s hs => (div_le_one (pos s (Finset.mem_filter.mp hs).1)).mpr
        (not_le.mp (Finset.mem_filter.mp hs).2).le)
    intro a ha b hb h
    have ap := pos a (Finset.mem_filter.mp ha).1
    have bp := pos b (Finset.mem_filter.mp hb).1
    right
    field_simp
    linarith
  apply le_trans _ ((add_le_add lo hi).trans (by norm_num))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  unfold factor
  split <;> simp

end SquarePacking.WastedSpace.TailProfiles
