module

public import SquarePacking.HypercubePacking.HeightSections
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Projecting a horizontal section onto intrinsic coordinates

Deleting one intrinsic coordinate maps a section to a band in the remaining
unit cube. Its Jacobian is the absolute component of the physical normal along
the deleted axis. The formula uses closed bands, including at supporting faces.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking.UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

private def frameMatrix := LinearMap.toMatrix' q.frame.toLinearMap

private theorem transpose_mul_frameMatrix :
    q.frameMatrix.transpose * q.frameMatrix = 1 := by
  have ht : q.frameMatrix.transpose = LinearMap.toMatrix' q.frame.symm.toLinearMap := by
    ext i j
    change q.heightRow i j = q.frame.symm (Pi.single j 1) i
    rw [q.height_displacement]
    simp [Pi.single_apply]
  rw [ht, frameMatrix, ← LinearMap.toMatrix'_comp]
  have he : q.frame.symm.toLinearMap.comp q.frame.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact q.frame.symm_apply_apply v
  rw [he, LinearMap.toMatrix'_id]

private def sectionMatrix (j : Fin (m + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  q.frameMatrix.submatrix j.succAbove (0 : Fin (m + 1)).succAbove

private theorem abs_det_sectionMatrix (j : Fin (m + 1)) :
    |(q.sectionMatrix j).det| = |q.heightRow 0 j| := by
  let A := q.frameMatrix
  have hO : A.transpose * A = 1 := q.transpose_mul_frameMatrix
  have hd : |A.det| = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith)
  have hc : A.adjugate = A.det • A.transpose := by
    calc
      A.adjugate = (A.transpose * A) * A.adjugate := by rw [hO, Matrix.one_mul]
      _ = A.det • A.transpose := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => |M 0 j|) hc
  change |A.adjugate 0 j| = |A.det * A j 0| at h
  rw [abs_mul, hd, one_mul, Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow] at h
  simpa [sectionMatrix, A, frameMatrix, heightRow] using h

/-- The band cut out by the remaining normal components at centered height `s`. -/
def sectionBand (j : Fin (m + 1)) (s : ℝ) : Set (Point m) :=
  {v | (∀ i, |v i| ≤ 1 / 2) ∧
    |s - ∑ i, q.heightRow 0 (j.succAbove i) * v i| ≤ |q.heightRow 0 j| / 2}

theorem isClosed_sectionBand (j : Fin (m + 1)) (s : ℝ) : IsClosed (q.sectionBand j s) := by
  change IsClosed ({v : Point m | ∀ i, |v i| ≤ 1 / 2} ∩
    {v | |s - ∑ i, q.heightRow 0 (j.succAbove i) * v i| ≤ |q.heightRow 0 j| / 2})
  rw [show {v : Point m | ∀ i, |v i| ≤ 1 / 2} =
    ⋂ i, {v : Point m | |v i| ≤ 1 / 2} by ext; simp]
  exact (isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem sectionMatrix_apply (j : Fin (m + 1)) (w : Point m) :
    (q.sectionMatrix j).toLin' w = j.removeNth (q.frame (Fin.cons (0 : ℝ) w)) := by
  funext i
  have h := congrFun (LinearMap.toMatrix'_mulVec q.frame.toLinearMap (Fin.cons (0 : ℝ) w))
    (j.succAbove i)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
  simpa [sectionMatrix, frameMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.removeNth, Matrix.submatrix] using h

private theorem sectionAt_eq_preimage (j : Fin (m + 1)) (hj : q.heightRow 0 j ≠ 0) (s : ℝ) :
    q.sectionAt (q.center 0 + s) =
      (q.sectionMatrix j).toLin' ⁻¹'
        ((fun w => j.removeNth (q.coord (Fin.cons (q.center 0 + s) (0 : Point m))) + w) ⁻¹'
          q.sectionBand j s) := by
  let z := q.center 0 + s
  ext w
  let p := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) z w
  have hp : p = Fin.cons z (0 : Point m) + Fin.cons (0 : ℝ) w := by
    funext i
    refine Fin.cases (by simp [p]) (fun k => by simp [p]) i
  have hcoords : q.coord p = q.coord (Fin.cons z (0 : Point m)) + q.frame (Fin.cons (0 : ℝ) w) := by
    rw [hp, coord, show Fin.cons z (0 : Point m) + Fin.cons (0 : ℝ) w - q.center =
      (Fin.cons z (0 : Point m) - q.center) + Fin.cons (0 : ℝ) w by abel, map_add]
    rfl
  have hh := q.height_displacement 0 (q.coord p)
  rw [coord, q.frame.symm_apply_apply, Fin.sum_univ_succAbove _ j] at hh
  change z - q.center 0 = q.heightRow 0 j * q.coord p j +
    ∑ i, q.heightRow 0 (j.succAbove i) * q.coord p (j.succAbove i) at hh
  have hsum : s - ∑ i, q.heightRow 0 (j.succAbove i) * q.coord p (j.succAbove i) =
      q.heightRow 0 j * q.coord p j := by dsimp [z] at hh; linarith
  have he : j.removeNth (q.coord (Fin.cons z (0 : Point m))) + (q.sectionMatrix j).toLin' w =
      j.removeNth (q.coord p) := by rw [sectionMatrix_apply, hcoords]; rfl
  change p ∈ q.closedTile ↔ j.removeNth (q.coord (Fin.cons z (0 : Point m))) +
    (q.sectionMatrix j).toLin' w ∈ q.sectionBand j s
  rw [he, mem_closedTile, Fin.forall_iff_succAbove j]
  change _ ↔ (∀ i, |q.coord p (j.succAbove i)| ≤ 1 / 2) ∧
    |s - ∑ i, q.heightRow 0 (j.succAbove i) * q.coord p (j.succAbove i)| ≤ |q.heightRow 0 j| / 2
  rw [hsum, abs_mul, div_eq_mul_inv (|q.heightRow 0 j|), mul_le_mul_iff_right₀ (abs_pos.mpr hj)]
  simp [and_comm]

/-- Exact section formula in every dimension, at every height. -/
theorem sectionDensity_eq_band (j : Fin (m + 1)) (hj : q.heightRow 0 j ≠ 0) (s : ℝ) :
    q.sectionDensity s = ENNReal.ofReal |q.heightRow 0 j|⁻¹ * volume (q.sectionBand j s) := by
  have hd : LinearMap.det (q.sectionMatrix j).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact abs_ne_zero.mp ((q.abs_det_sectionMatrix j).trans_ne (abs_ne_zero.mpr hj))
  rw [sectionDensity, q.sectionAt_eq_preimage j hj s, Measure.addHaar_preimage_linearMap volume hd,
    LinearMap.det_toLin', abs_inv, q.abs_det_sectionMatrix, measure_preimage_add]

/-- The intrinsic band has volume equal to the section area times the normal component. -/
theorem normal_mul_sectionArea (j : Fin (m + 1)) (hj : q.heightRow 0 j ≠ 0) (s : ℝ) :
    |q.heightRow 0 j| * q.sectionArea s = volume.real (q.sectionBand j s) := by
  rw [sectionArea, q.sectionDensity_eq_band j hj, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hj), one_mul, measureReal_def]

end SquarePacking.HypercubePacking.UnitCube
