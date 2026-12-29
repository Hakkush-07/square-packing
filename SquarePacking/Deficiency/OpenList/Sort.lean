module

public import SquarePacking.Deficiency.OpenList.Steps
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! # Sorting signed samples by magnitude

Insert each new magnitude into the sorted list of earlier visits. If it
splits a gap, the previous visit was on one side of that gap. One piece
is paid for by the new jump, the other by the old gap. This works for
any nondecreasing charge, including the indicator of a length threshold.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.OpenList

def levels (p : List ℝ) : List ℝ := (p.reverse.map abs).insertionSort (· ≤ ·)

theorem mem_levels {p : List ℝ} {z : ℝ} :
    z ∈ levels p ↔ ∃ x ∈ p, |x| = z := by
  simp [levels, List.mem_insertionSort]

theorem levels_sorted (p : List ℝ) : (levels p).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

theorem levels_nonneg {p : List ℝ} {z : ℝ} (h : z ∈ levels p) : 0 ≤ z := by
  obtain ⟨x, _, rfl⟩ := mem_levels.mp h
  exact abs_nonneg _

variable {f : ℝ → ℝ}

private theorem inside_gap (hf : Monotone f) {a x b y : ℝ}
    (h₁ : a ≤ x) (h₂ : x ≤ b) (hy : y ≤ a ∨ b ≤ y) :
    f |x - a| + f |b - x| ≤ f |b - a| + f |x - y| := by
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂),
    abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
  rcases hy with hy | hy
  · rw [add_comm]
    exact add_le_add (hf (by linarith)) (hf (by linarith [le_abs_self (x - y)]))
  · exact add_le_add (hf (by linarith)) (hf (by linarith [neg_le_abs (x - y)]))

private theorem insert_cost (hf : Monotone f) {a x y : ℝ} {p : List ℝ}
    (hs : p.Pairwise (· ≤ ·)) (ha : ∀ z ∈ p, a ≤ z) (hx : a ≤ x)
    (hy : y ≤ a ∨ y ∈ p) :
    steps f a (p.orderedInsert (· ≤ ·) x) ≤ steps f a p + f |x - y| := by
  induction p generalizing a with
  | nil =>
    have h := hy.resolve_right (by simp)
    simp only [List.orderedInsert_nil, steps, add_zero, zero_add]
    exact hf (by rw [abs_of_nonneg (sub_nonneg.mpr hx)]; linarith [le_abs_self (x - y)])
  | cons b p ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp hs
    have far : y ≤ a ∨ b ≤ y := by
      rcases hy with left | right
      · exact Or.inl left
      rcases List.mem_cons.mp right with rfl | h
      · exact Or.inr le_rfl
      · exact Or.inr (first y h)
    by_cases hb : x ≤ b
    · rw [List.orderedInsert_cons_of_le _ _ hb, steps, steps, steps]
      linarith only [inside_gap hf hx hb far]
    · have prev : y ≤ b ∨ y ∈ p := by
        rcases hy with h | h
        · exact Or.inl (h.trans (ha b List.mem_cons_self))
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl le_rfl
        · exact Or.inr h
      rw [List.orderedInsert_of_not_le _ _ hb, steps, steps, add_assoc]
      exact add_le_add le_rfl (ih rest first (le_of_not_ge hb) prev)

/-- The sorted gaps can be charged to the original signed steps for
every nondecreasing price. No deletion or distinctness hypothesis. -/
theorem sort_le (hf : Monotone f) (p : List ℝ) : steps f 0 (levels p) ≤ steps f 0 p := by
  induction p using List.reverseRecOn with
  | nil => simp [levels, steps]
  | append_singleton p x ih =>
    have prev : |p.getLastD 0| ≤ 0 ∨ |p.getLastD 0| ∈ levels p := by
      rcases last_mem p 0 with e | h
      · left; rw [e, abs_zero]
      · exact Or.inr (mem_levels.mpr ⟨_, h, rfl⟩)
    have add : levels (p ++ [x]) = (levels p).orderedInsert (· ≤ ·) |x| := by
      simp [levels, List.insertionSort_cons]
    rw [add, steps_snoc]
    exact (insert_cost hf (levels_sorted p) (fun _ => levels_nonneg) (abs_nonneg x) prev).trans
      (add_le_add ih (hf (abs_abs_sub_abs_le_abs_sub _ _)))

theorem sorted_cost_le (p : List ℝ) : cost (levels p) ≤ cost p :=
  sort_le (fun _ _ h => Real.sqrt_le_sqrt h) p

theorem threshold_count (p : List ℝ) (r : ℝ) :
    steps (fun d => if r ≤ d then 1 else 0) 0 (levels p) ≤
      steps (fun d => if r ≤ d then 1 else 0) 0 p := by
  apply sort_le
  intro a b hab
  by_cases h : r ≤ a
  · simp [h, h.trans hab]
  · simp [h]; split <;> norm_num

end SquarePacking.Deficiency.OpenList
