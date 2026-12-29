module

public import SquarePacking.Deficiency.WallPrice.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the tilt cutoffs on a fixed sample

The first admissible cutoff depends on the sampled values at
the height under consideration, including both exterior zeros. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Sampling
open scoped Topology

/-- One finite set covers both orders and every strip at a fixed height. -/
theorem eventually_window {α X : Type*} [Finite α] (xs : List X) (u : α → X → ℝ)
    {s : ℕ → ℝ} (shrink : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 3 * s j ≤ 1 ∧ ∀ i : α, ∀ p ∈ 0 :: xs.map (u i),
      ∀ q ∈ 0 :: xs.map (u i), p ≠ q →
        (s j) ^ 2 ≤ |q - p| ∧ |q - p| * (s j) ^ 2 ≤ 1 := by
  classical
  let _ := Fintype.ofFinite α
  let values := Finset.univ.biUnion (fun i => (0 :: xs.map (u i)).toFinset)
  have window : ∀ᶠ j in atTop, ∀ p ∈ values, ∀ q ∈ values, p ≠ q →
      (s j) ^ 2 ≤ |q - p| ∧ |q - p| * (s j) ^ 2 ≤ 1 := by
    refine (eventually_all_finset _).mpr fun p _ => (eventually_all_finset _).mpr fun q _ => ?_
    by_cases eq : p = q
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    have d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq))
    have sq : Tendsto (fun j => (s j) ^ 2) atTop (𝓝 0) := by simpa using shrink.pow 2
    filter_upwards [sq.eventually (gt_mem_nhds d),
      (sq.const_mul |q - p|).eventually (gt_mem_nhds (by simp : |q - p| * 0 < 1))]
      with j lo hi
    exact fun _ => ⟨le_of_lt lo, le_of_lt hi⟩
  filter_upwards [window, (shrink.const_mul 3).eventually
    (gt_mem_nhds (by norm_num : (3 : ℝ) * 0 < 1))] with j h small
  refine ⟨le_of_lt small, fun i p hp q hq => h p ?_ q ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hp⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hq⟩

end SquarePacking.Deficiency.WallPrice
