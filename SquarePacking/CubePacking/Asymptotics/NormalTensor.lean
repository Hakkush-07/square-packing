module

public import SquarePacking.CubePacking.Asymptotics.FaceFlux
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # The tensor carried by an oriented cube

With intrinsic weights wⱼ the tile carries R diag(wⱼ) Rᵀ. This identifies its
row fluxes and determinant for both the angular and horizontal weights. -/

public section
noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace SquarePacking.HypercubePacking.UnitCube

/-- The orthogonal matrix whose columns are the physical unit face normals. -/
@[expose] def normalMatrix (q : UnitCube 3) : Matrix (Fin 3) (Fin 3) ℝ := q.heightRow

@[simp] theorem normalMatrix_apply (q : UnitCube 3) (i j : Fin 3) :
    q.normalMatrix i j = q.heightRow i j := rfl

theorem normalMatrix_orthogonal (q : UnitCube 3) :
    q.normalMatrix.transpose * q.normalMatrix = 1 := by
  apply Matrix.ext
  intro j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ u, q.heightRow u j * q.heightRow u l) = _
  have h := q.orientation.inner_map_map (EuclideanSpace.single l (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ))
  change ⟪q.faceNormal l, q.faceNormal j⟫ = _ at h
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_right] at h
  simpa [dotProduct, faceNormal_apply, eq_comm] using h

/-- The symmetric tensor with a prescribed scalar weight on each positive face normal. -/
def normalTensor (q : UnitCube 3) (w : Euclidean 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  q.normalMatrix * diagonal (fun j => w (q.faceNormal j)) * q.normalMatrix.transpose

/-- Each row is the tile flux with normal weight n ↦ w(n)nᵢ. -/
theorem normalTensor_row (q : UnitCube 3) (w : Euclidean 3 → ℝ) (i l : Fin 3) :
    q.normalTensor w i l = q.faceFlux (fun n => w n * n i) l := by
  rw [normalTensor, Matrix.mul_apply, q.faceFlux_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [normalMatrix, faceNormal_apply]
  ring

theorem normalTensor_posSemidef (q : UnitCube 3) {w : Euclidean 3 → ℝ}
    (hw : ∀ j, 0 ≤ w (q.faceNormal j)) : (q.normalTensor w).PosSemidef := by
  have hd := Matrix.posSemidef_diagonal_iff.mpr hw
  simpa only [normalTensor, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same q.normalMatrix

/-- The determinant in the three-dimensional energy is the product of the three
intrinsic angular weights, with no restriction on the orientation. -/
theorem det_normalTensor (q : UnitCube 3) (w : Euclidean 3 → ℝ) :
    (q.normalTensor w).det = ∏ j, w (q.faceNormal j) := by
  have h := congrArg Matrix.det q.normalMatrix_orthogonal
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [normalTensor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  calc
    _ = (q.normalMatrix.det * q.normalMatrix.det) * ∏ j, w (q.faceNormal j) := by ring
    _ = _ := by rw [h, one_mul]

private theorem vanishes_off_axis (q : UnitCube 3) {a j : Fin 3}
    (h : |q.heightRow a j| = 1) :
    (∀ i ≠ a, q.heightRow i j = 0) ∧ (∀ l ≠ j, q.heightRow a l = 0) := by
  have hsq : q.heightRow a j ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
  constructor
  · intro i hi
    have hs := Finset.add_sum_erase Finset.univ (fun u => q.heightRow u j ^ 2) (Finset.mem_univ a)
    rw [q.sum_sq_heightColumn, hsq] at hs
    have hb := Finset.single_le_sum (s := Finset.univ.erase a) (f := fun u => q.heightRow u j ^ 2)
      (fun u _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    nlinarith
  · intro l hl
    have hs := Finset.add_sum_erase Finset.univ (fun u => q.heightRow a u ^ 2) (Finset.mem_univ j)
    rw [q.sum_sq_heightRow, hsq] at hs
    have hb := Finset.single_le_sum (s := Finset.univ.erase j) (f := fun u => q.heightRow a u ^ 2)
      (fun u _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
    nlinarith

/-- In a locally axial cube both horizontal-vertical entries vanish for the uncut
weight |nₓnᵧ|, regardless of which axis is aligned. -/
theorem axial_mixed_tensor_eq_zero (q : UnitCube 3) {a j : Fin 3}
    (ha : |q.heightRow a j| = 1) (i : Fin 3) (hi : i ≠ 2) :
    q.normalTensor (fun n => |n 0 * n 1|) i 2 = 0 := by
  rw [q.normalTensor_row, q.faceFlux_apply]
  apply Finset.sum_eq_zero
  intro l _
  simp only [faceNormal_apply]
  obtain ⟨hc, hr⟩ := q.vanishes_off_axis ha
  by_cases e : l = j
  · subst l
    fin_cases a
    · simp [hc 2 (by decide)]
    · simp [hc 2 (by decide)]
    · simp [hc i hi]
  · have hz := hr l e
    fin_cases a
    · change q.heightRow 0 l = 0 at hz
      simp [hz]
    · change q.heightRow 1 l = 0 at hz
      simp [hz]
    · change q.heightRow 2 l = 0 at hz
      simp [hz]

end SquarePacking.HypercubePacking.UnitCube
