module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Orthogonal coordinates for planar piercing

A frame sends a physical point to its two coordinates in a square's axes.
We use both rotations and reflected frames when comparing a triangle to
the standard triangular lattice.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

abbrev Frame := Euclidean 2 ≃ₗᵢ[ℝ] Euclidean 2

/-- The orthogonal matrix with columns `(a,b)` and `(-c,d)`. -/
def Frame.ofColumns (a b c d : ℝ) (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (hperp : a * c = b * d) : Frame :=
  LinearIsometry.toLinearIsometryEquiv
    ({ toFun := fun p => WithLp.toLp 2 ![a * p 0 - c * p 1, b * p 0 + d * p 1]
       map_add' p q := by
         ext i
         fin_cases i <;> simp <;> ring
       map_smul' r p := by
         ext i
         fin_cases i <;> simp <;> ring
       norm_map' p := by
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
         change (a * p 0 - c * p 1) ^ 2 + (b * p 0 + d * p 1) ^ 2 =
           p 0 ^ 2 + p 1 ^ 2
         linear_combination p 0 ^ 2 * h₁ + p 1 ^ 2 * h₂ - 2 * p 0 * p 1 * hperp
       } : Euclidean 2 →ₗᵢ[ℝ] Euclidean 2) rfl

/-- Rotation with prescribed cosine and sine. -/
def Frame.ofCosSin (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Frame :=
  .ofColumns c s s c h ((add_comm ..).trans h) (mul_comm ..)

def project (R : Frame) (p : Point 2) : Point 2 := (R (WithLp.toLp 2 p)).ofLp

def square (R : Frame) (x : Point 2) : UnitCube 2 := ⟨x, R.symm⟩

theorem mem_square (R : Frame) (p x : Point 2) : p ∈ (square R x).closedTile ↔
    ∀ i, |project R p i - project R x i| ≤ 1 / 2 := by
  rw [UnitCube.mem_closedTile]
  change (∀ i, |(R (WithLp.toLp 2 (p - x))).ofLp i| ≤ 1 / 2) ↔ _
  simp [project]

theorem mem_square_comm (R : Frame) (p x : Point 2) :
    p ∈ (square R x).closedTile ↔ x ∈ (square R p).closedTile := by
  rw [mem_square, mem_square]
  exact forall_congr' fun i => by rw [abs_sub_comm]

theorem project_sq (R : Frame) (p q : Point 2) :
    (project R p 0 - project R q 0) ^ 2 + (project R p 1 - project R q 1) ^ 2 =
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  have h := congrArg (fun r : ℝ => r ^ 2) (R.norm_map (WithLp.toLp 2 (p - q)))
  simpa [project, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h

theorem component_sq_le (p q : Point 2) (k : Fin 2) :
    (p k - q k) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  fin_cases k
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem square_distance {R : Frame} {p q : Point 2}
    (hq : q ∈ (square R p).closedTile) (k : Fin 2) : |q k - p k| ≤ 1 := by
  have h := (mem_square R q p).mp hq
  have bound (i : Fin 2) : (project R q i - project R p i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  refine abs_le_of_sq_le_sq ((component_sq_le q p k).trans ?_) (by norm_num)
  rw [← project_sq R]
  linarith only [bound 0, bound 1]

end SquarePacking.Piercing.Planar
