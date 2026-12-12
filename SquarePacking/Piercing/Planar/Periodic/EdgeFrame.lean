module

public import SquarePacking.Piercing.Planar.Periodic.Disks
import SquarePacking.Piercing.Planar.Periodic.Rotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Centred coordinates for a planar edge

Rotate the vector y − x by the negative of its argument, so the
midpoint becomes the origin and y lies on the positive horizontal axis.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

theorem edge_frame {x y : Point 2} {t : ℝ} (ht : 0 < t)
    (hd : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = t ^ 2) :
    ∃ R : Frame, project R (x - (fun i => (x i + y i) / 2)) = ![-t / 2, 0] ∧
      project R (y - (fun i => (x i + y i) / 2)) = ![t / 2, 0] := by
  let o : Point 2 := fun i => (x i + y i) / 2
  let v : Fin 3 → Point 2 := ![y, x, o]
  let R := rotation (-direction v 0)
  have hl : sideLength v 0 = t := by
    apply (sq_eq_sq₀ (sideLength_nonneg v 0) ht.le).mp
    rw [sideLength_sq]
    change (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = _
    linarith only [hd]
  have h₀ : project R y 0 - project R x 0 = t := by
    have h := side_x v (-direction v 0) 0
    rw [hl, neg_add_cancel, cos_zero, mul_one] at h
    exact h
  have h₁ : project R y 1 - project R x 1 = 0 := by
    have h := side_y v (-direction v 0) 0
    rw [neg_add_cancel, sin_zero, mul_zero] at h
    exact h
  have shift (p : Point 2) (i : Fin 2) :
      project R (p - o) i = project R p i - (project R x i + project R y i) / 2 := by
    rw [show o = (2 : ℝ)⁻¹ • (x + y) by ext; simp [o, div_eq_inv_mul]]
    simp [project, div_eq_inv_mul, mul_add]
  refine ⟨R, ?_, ?_⟩
  all_goals
    funext i
    rw [shift]
    fin_cases i <;> simp <;> linarith only [h₀, h₁]

end SquarePacking.Piercing.Planar
