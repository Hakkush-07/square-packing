module

public import SquarePacking.Piercing.Planar.Periodic.Separation
import Mathlib.Tactic.Linarith

/-! # Periodic marks near an edge midpoint

In a disk of radius two, a wide period lattice allows at most one
translate of each mark in the finite motif.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

private theorem near_component {R : Frame} {x : Point 2}
    (h : project R x 0 ^ 2 + project R x 1 ^ 2 ≤ 4) (i : Fin 2) : |x i| ≤ 2 := by
  have eq : project R x 0 ^ 2 + project R x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simpa [project] using project_sq R x 0
  rw [eq] at h
  have hcomp := component_sq_le x 0 i
  simp only [Pi.zero_apply, sub_zero] at hcomp
  exact abs_le_of_sq_le_sq (hcomp.trans (h.trans (by norm_num))) (by norm_num)

theorem finite_near {P : PeriodicCover 2} (hw : Wide P) (R : Frame) (o : Point 2) :
    {z ∈ localMarks P R o | z 0 ^ 2 + z 1 ^ 2 ≤ 4}.Finite := by
  let near (p : Point 2) : Set (Point 2) :=
    {z | (∃ u : P.periods, z = project R (p + u.val - o)) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 4}
  have one (p : Point 2) : (near p).Subsingleton := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩ _ ⟨⟨v, rfl⟩, hv⟩
    have eq : u = v := by
      apply hw
      intro i
      have a := abs_le.mp (near_component hu i)
      have b := abs_le.mp (near_component hv i)
      simp only [Pi.sub_apply, Pi.add_apply] at a b
      rw [abs_le]
      constructor <;> linarith only [a, b]
    rw [eq]
  refine (P.marks.finite_toSet.biUnion (fun p _ => (one p).finite)).subset ?_
  rintro z ⟨⟨_, ⟨p, hp, u, rfl⟩, rfl⟩, hz⟩
  exact Set.mem_iUnion₂.mpr ⟨p, hp, ⟨u, rfl⟩, hz⟩

end SquarePacking.Piercing.Planar
