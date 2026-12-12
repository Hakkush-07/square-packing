module

public import SquarePacking.Piercing.Planar.Periodic.Incidence
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting the edges of a triangular face

The mesh estimates take the sides in order of increasing length.
Each edge permutation determines a vertex permutation by matching the
opposite vertices. This may reverse orientation, so we keep track of
the unordered endpoints of each edge.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

theorem distanceSq_comm (x y : Point 2) : distanceSq x y = distanceSq y x := by
  unfold distanceSq
  ring

private theorem height_swap (t a b A : ℝ) : sideHeight t a b A = sideHeight t b a A := by
  rw [sideHeight, sideHeight, add_comm (a ^ 2)]

variable (v : Fin 3 → Point 2)

theorem area_at (j : Fin 3) :
    area v = |turn (v j) (v (j + 1)) (v (j + 2))| / 2 := by
  change |turn (v 0) (v 1) (v 2)| / 2 = _
  fin_cases j
  · rfl
  · rw [turn_cycle]; rfl
  · rw [← turn_cycle]; rfl

private theorem wrap (j : Fin 3) : j + 2 + 1 = j := by decide +revert

private theorem twice (j : Fin 3) : j + 1 + 1 = j + 2 := by decide +revert

theorem circumHeight_at (j : Fin 3) :
    circumHeight v j = sideHeight (sideLength v j)
      (√(distanceSq (v j) (v (j + 2)))) (√(distanceSq (v (j + 1)) (v (j + 2)))) (area v) := by
  have h : circumHeight v j =
      sideHeight (sideLength v j) (sideLength v (j + 2)) (sideLength v (j + 1)) (area v) := by
    fin_cases j
    · exact height_swap (sideLength v 0) (sideLength v 1) (sideLength v 2) _
    · rfl
    · exact height_swap (sideLength v 2) (sideLength v 0) (sideLength v 1) _
  have len (i) : sideLength v i = √(distanceSq (v i) (v (i + 1))) := rfl
  rw [h, len (j + 2), len (j + 1), wrap, twice, distanceSq_comm (v (j + 2))]

/-- Map each sorted edge index to the original index. -/
def edgeOrder : Equiv.Perm (Fin 3) := Tuple.sort (sideLength v)

/-- Vertex j is opposite the edge numbered j+1. -/
def vertexOrder : Equiv.Perm (Fin 3) :=
  ((Equiv.addRight 1).trans (edgeOrder v)).trans (Equiv.addRight 2)

def sortedFace : Fin 3 → Point 2 := v ∘ vertexOrder v

theorem sortedFace_perm : ∃ σ : Equiv.Perm (Fin 3), sortedFace v = v ∘ σ :=
  ⟨vertexOrder v, rfl⟩

private theorem sorted_tip (j : Fin 3) :
    sortedFace v (j + 2) = v (edgeOrder v j + 2) := by
  change v (edgeOrder v (j + 2 + 1) + 2) = _
  rw [wrap]

private theorem sorted_ends (j : Fin 3) :
    (sortedFace v j = v (edgeOrder v j) ∧ sortedFace v (j + 1) = v (edgeOrder v j + 1)) ∨
    (sortedFace v j = v (edgeOrder v j + 1) ∧ sortedFace v (j + 1) = v (edgeOrder v j)) := by
  have ends : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b + 2 = a ∧ c + 2 = a + 1) ∨ (b + 2 = a + 1 ∧ c + 2 = a) := by decide
  have h := ends (edgeOrder v j) (edgeOrder v (j + 1)) (edgeOrder v (j + 2))
    ((edgeOrder v).injective.ne (by decide +revert))
    ((edgeOrder v).injective.ne (by decide +revert))
    ((edgeOrder v).injective.ne (by decide +revert))
  have val (i) : sortedFace v i = v (edgeOrder v (i + 1) + 2) := rfl
  rw [val, val (j + 1), twice]
  exact h.imp (fun h => ⟨congrArg v h.1, congrArg v h.2⟩)
    (fun h => ⟨congrArg v h.1, congrArg v h.2⟩)

theorem sortedFace_length (j : Fin 3) :
    sideLength (sortedFace v) j = sideLength v (edgeOrder v j) := by
  change √(distanceSq (sortedFace v j) (sortedFace v (j + 1))) =
    √(distanceSq (v (edgeOrder v j)) (v (edgeOrder v j + 1)))
  rcases sorted_ends v j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, distanceSq_comm]

theorem sortedFace_ordered : Monotone (sideLength (sortedFace v)) := by
  rw [show sideLength (sortedFace v) = sideLength v ∘ edgeOrder v from
    funext (sortedFace_length v)]
  exact Tuple.monotone_sort _

theorem sortedFace_area : area (sortedFace v) = area v := by
  rw [area_at _ 0, area_at v (edgeOrder v 0), sorted_tip]
  rcases sorted_ends v 0 with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, turn_swap, abs_neg]

theorem sortedFace_midpoint (j : Fin 3) :
    midpoint (sortedFace v) j = midpoint v (edgeOrder v j) := by
  funext i
  unfold midpoint
  rcases sorted_ends v j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, add_comm]

theorem sortedFace_height (j : Fin 3) :
    circumHeight (sortedFace v) j = circumHeight v (edgeOrder v j) := by
  rw [circumHeight_at, circumHeight_at, sortedFace_length, sorted_tip, sortedFace_area]
  rcases sorted_ends v j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, height_swap]

open Classical in
theorem sortedFace_edges (hit : Point 2 → Prop) :
    (∑ j, if hit (sortedFace v j) ∧ hit (sortedFace v (j + 1)) then 1 else 0) =
      (∑ j, if hit (v j) ∧ hit (v (j + 1)) then 1 else 0 : ℕ) := by
  refine Eq.trans ?_ (Equiv.sum_comp (edgeOrder v)
    (fun j => if hit (v j) ∧ hit (v (j + 1)) then (1 : ℕ) else 0))
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases sorted_ends v j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · simp only [a, b, and_comm]

theorem sortedFace_selected (hit : Point 2 → Prop) :
    (∀ j, hit (sortedFace v j)) ↔ ∀ j, hit (v j) :=
  ((vertexOrder v).surjective.forall (p := fun i => hit (v i))).symm

end SquarePacking.Piercing.Planar
