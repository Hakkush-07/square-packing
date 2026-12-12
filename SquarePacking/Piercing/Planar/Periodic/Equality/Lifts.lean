module

public import SquarePacking.Piercing.Planar.Lattice
public import SquarePacking.Piercing.Planar.Periodic.Delaunay
public import SquarePacking.Piercing.Planar.Periodic.Finite
public import SquarePacking.Piercing.Planar.Periodic.Rigidity

/-! # Edges in the equality case

Every edge of a mesh attaining the sharp bound has length one. Lift
this conclusion to all period translates and all vertex orders.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real

/-- An isometric image of the triangular lattice of spacing one. -/
def IsTriangular (S : Set (Point 2)) : Prop :=
  ∃ x : Point 2, ∃ R : Frame, S = {p | ∃ m n : ℤ, p = x + project R (triangularPoint m n)}

namespace Mesh

variable {P : PeriodicCover 2} (M : Mesh P)

/-- Lift all the faces out of the fundamental cell and allow any vertex order. -/
def tri (x y z : Point 2) : Prop :=
  ∃ i : Fin (2 * M.n), ∃ t : P.periods, ∃ j k l : Fin 3, j ≠ k ∧ k ≠ l ∧ l ≠ j ∧
    x = M.v i j + t.val ∧ y = M.v i k + t.val ∧ z = M.v i l + t.val

theorem unit_edges (he : M.InducedEuler) (eq : P.cost = 2 / √3)
    {x y z} (h : M.tri x y z) : unitApart x y := by
  obtain ⟨i, t, j, k, _, ne, _, _, rfl, rfl, _⟩ := h
  have edge (s : Fin 3) : unitApart (M.v i s) (M.v i (s + 1)) := by
    have hs : sideLength (M.v i) s = 1 := by
      rw [← M.face_side]
      obtain ⟨ha, hb, hc⟩ := M.unit_sides he eq i
      fin_cases s
      · exact ha
      · exact hb
      · exact hc
    rw [unitApart, ← sideLength_sq, hs, one_pow]
  simp only [unitApart, Pi.add_apply, add_sub_add_right_eq_sub]
  rcases (show ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 by decide) j k ne with rfl | rfl
  · exact edge j
  · exact (edge k).symm

end Mesh

end SquarePacking.Piercing.Planar
