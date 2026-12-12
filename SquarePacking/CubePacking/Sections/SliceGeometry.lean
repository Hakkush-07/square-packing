module

public import SquarePacking.CubePacking.Sections.Capacity
public import SquarePacking.CubePacking.Sections.UniformTail
import Mathlib.Tactic.LinearCombination

/-! # Changing variables from a horizontal section to its intrinsic projection -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.UnitCube

private def matrix (q : UnitCube) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (q.frame : Point3 →ₗ[ℝ] Point3)

private def minorMatrix (q : UnitCube) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => q.matrix i.succ j.castSucc

private theorem abs_det_frame (q : UnitCube) : |q.matrix.det| = 1 := by
  have hmp : MeasurePreserving q.frame.symm volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp (q.orientation.measurePreserving.comp
      (PiLp.volume_preserving_toLp (Fin 3)))
  have h := hmp.measure_preimage (s := container 1) measurableSet_Icc.nullMeasurableSet
  change volume (q.frame.symm.toLinearEquiv ⁻¹' container 1) = _ at h
  rw [Measure.addHaar_preimage_linearEquiv volume q.frame.symm.toLinearEquiv, volume_container] at h
  simp only [ENNReal.ofReal_one, one_pow, mul_one] at h
  rw [matrix, LinearMap.det_toMatrix']
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using congrArg ENNReal.toReal h

private theorem abs_det_minor (q : UnitCube) : |q.minorMatrix.det| = |q.verticalRow 0| := by
  let M := q.matrix
  let γ := q.verticalRow
  have row (j : Fin 3) : γ 0 * M 0 j + γ 1 * M 1 j + γ 2 * M 2 j =
      (Pi.single j (1 : ℝ) : Point3) 2 := by
    have h := q.height_displacement (q.frame (Pi.single j 1))
    rw [q.frame.symm_apply_apply, Fin.sum_univ_three] at h
    exact h.symm
  have h₀ : γ 0 * M 0 0 + γ 1 * M 1 0 + γ 2 * M 2 0 = 0 := by simpa using row 0
  have h₁ : γ 0 * M 0 1 + γ 1 * M 1 1 + γ 2 * M 2 1 = 0 := by simpa using row 1
  have h₂ : γ 0 * M 0 2 + γ 1 * M 1 2 + γ 2 * M 2 2 = 1 := by simpa using row 2
  have hdet : q.minorMatrix.det = γ 0 * M.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    change M 1 0 * M 2 1 - M 1 1 * M 2 0 = _
    linear_combination -(M 1 1 * M 2 2 - M 1 2 * M 2 1) * h₀ +
      (M 1 0 * M 2 2 - M 1 2 * M 2 0) * h₁ - (M 1 0 * M 2 1 - M 1 1 * M 2 0) * h₂
  rw [hdet, abs_mul, show |M.det| = 1 from q.abs_det_frame, mul_one]

private def project (q : UnitCube) (z : ℝ) (p : SquarePacking.Point) : SquarePacking.Point :=
  (q.coord (atHeight z p) 1 + 1 / 2, q.coord (atHeight z p) 2 + 1 / 2)

private theorem sectionAt_eq_preimage (q : UnitCube) (z : ℝ) (ha : 0 < q.verticalRow 0) :
    q.sectionAt z = q.project z ⁻¹' sectionBand (q.verticalRow 0) (q.verticalRow 1)
      (q.verticalRow 2) (z - q.center 2 + (∑ j, q.verticalRow j) / 2) := by
  ext p
  let u := q.coord (atHeight z p)
  let γ := q.verticalRow
  have hh := q.height_displacement u
  change q.frame.symm (q.frame (atHeight z p - q.center)) 2 = _ at hh
  rw [q.frame.symm_apply_apply, Fin.sum_univ_three] at hh
  change z - q.center 2 = γ 0 * u 0 + γ 1 * u 1 + γ 2 * u 2 at hh
  change atHeight z p ∈ q.closedTile ↔ _
  rw [mem_closedTile]
  change (∀ j, |u j| ≤ 1 / 2) ↔
    (((0 ≤ u 1 + 1/2 ∧ u 1 + 1/2 ≤ 1) ∧ (0 ≤ u 2 + 1/2 ∧ u 2 + 1/2 ≤ 1)) ∧
    γ 1 * (u 1 + 1/2) + γ 2 * (u 2 + 1/2) ∈
      Icc (z - q.center 2 + (∑ j, γ j)/2 - γ 0) (z - q.center 2 + (∑ j, γ j)/2))
  rw [Fin.sum_univ_three, hh]
  constructor
  · intro h
    obtain ⟨a, b⟩ := abs_le.mp (h 0)
    obtain ⟨c, d⟩ := abs_le.mp (h 1)
    obtain ⟨e, f⟩ := abs_le.mp (h 2)
    have h₁ := mul_le_mul_of_nonneg_left a ha.le
    have h₂ := mul_le_mul_of_nonneg_left b ha.le
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨⟨c, d⟩, ⟨e, f⟩⟩, ⟨a, b⟩⟩ j
    apply abs_le.mpr
    fin_cases j
    · constructor
      · apply (mul_le_mul_iff_right₀ ha).mp
        change γ 0 * _ ≤ γ 0 * u 0
        linarith
      · apply (mul_le_mul_iff_right₀ ha).mp
        change γ 0 * u 0 ≤ γ 0 * _
        linarith
    · change -(1 / 2) ≤ u 1 ∧ u 1 ≤ 1 / 2
      exact ⟨by linarith, by linarith⟩
    · change -(1 / 2) ≤ u 2 ∧ u 2 ≤ 1 / 2
      exact ⟨by linarith, by linarith⟩

private theorem project_eq_affine (q : UnitCube) (z : ℝ) (u : Fin 2 → ℝ) :
    MeasurableEquiv.finTwoArrow.symm (q.project z (MeasurableEquiv.finTwoArrow u)) =
      q.minorMatrix.toLin' u + MeasurableEquiv.finTwoArrow.symm (q.project z 0) := by
  let v : Point3 := ![u 0, u 1, 0]
  have hadd : atHeight z (MeasurableEquiv.finTwoArrow u) - q.center =
      v + (atHeight z 0 - q.center) := by
    ext j
    fin_cases j <;> simp [v, atHeight] <;> rfl
  have hmul := LinearMap.toMatrix'_mulVec (q.frame : Point3 →ₗ[ℝ] Point3) v
  have hv (i : Fin 2) : q.frame v i.succ = q.minorMatrix.toLin' u i := by
    have h := congrFun hmul i.succ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    change (q.frame : Point3 →ₗ[ℝ] Point3) v i.succ = _
    rw [← h, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [v, minorMatrix, matrix]
  ext i
  fin_cases i
  · change q.coord (atHeight z (MeasurableEquiv.finTwoArrow u)) 1 + 1/2 =
      q.minorMatrix.toLin' u 0 + (q.coord (atHeight z 0) 1 + 1/2)
    simp only [coord, hadd, map_add, Pi.add_apply, ← hv 0, show (0 : Fin 2).succ = 1 by decide]
    ring
  · change q.coord (atHeight z (MeasurableEquiv.finTwoArrow u)) 2 + 1/2 =
      q.minorMatrix.toLin' u 1 + (q.coord (atHeight z 0) 2 + 1/2)
    simp only [coord, hadd, map_add, Pi.add_apply, ← hv 1, show (1 : Fin 2).succ = 2 by decide]
    ring

/-- The area Jacobian of the projection onto intrinsic coordinates 1 and 2 is the
absolute vertical component of axis 0. -/
theorem section_area_eq (q : UnitCube) (z : ℝ) (ha : 0 < q.verticalRow 0) :
    volume.real (q.sectionAt z) = (q.verticalRow 0)⁻¹ *
      volume.real (sectionBand (q.verticalRow 0) (q.verticalRow 1) (q.verticalRow 2)
        (z - q.center 2 + (∑ j, q.verticalRow j) / 2)) := by
  let S := sectionBand (q.verticalRow 0) (q.verticalRow 1) (q.verticalRow 2)
    (z - q.center 2 + (∑ j, q.verticalRow j) / 2)
  let e : (Fin 2 → ℝ) ≃ᵐ SquarePacking.Point := MeasurableEquiv.finTwoArrow
  let t := e.symm (q.project z 0)
  let T := (fun v => v + t) ⁻¹' (e ⁻¹' S)
  have hS : MeasurableSet S := measurableSet_sectionBand ..
  have hT : volume T = volume S :=
    ((volume_preserving_finTwoArrow ℝ).comp (measurePreserving_add_right volume t)).measure_preimage
      hS.nullMeasurableSet
  have hsets : e ⁻¹' q.sectionAt z = q.minorMatrix.toLin' ⁻¹' T := by
    rw [q.sectionAt_eq_preimage z ha]
    ext u
    change q.project z (e u) ∈ S ↔ e (q.minorMatrix.toLin' u + t) ∈ S
    rw [← show e.symm (q.project z (e u)) = q.minorMatrix.toLin' u + t from q.project_eq_affine z u,
      e.apply_symm_apply]
  have hdet : |LinearMap.det q.minorMatrix.toLin'| = q.verticalRow 0 := by
    rw [LinearMap.det_toLin', q.abs_det_minor, abs_of_pos ha]
  have hne : LinearMap.det q.minorMatrix.toLin' ≠ 0 := by
    exact abs_ne_zero.mp (hdet.trans_ne ha.ne')
  have h := (volume_preserving_finTwoArrow ℝ).measure_preimage
    (q.measurableSet_sectionAt z).nullMeasurableSet
  change volume (e ⁻¹' q.sectionAt z) = _ at h
  rw [hsets, Measure.addHaar_preimage_linearMap volume hne, hT, abs_inv, hdet] at h
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]
    using (congrArg ENNReal.toReal h).symm

end SquarePacking.CubePacking.UnitCube
