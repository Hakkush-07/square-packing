module

public import SquarePacking.CubePacking.Sections.Capacity
import Mathlib.Data.Fin.Tuple.Sort

/-! # Vertical direction cosines and intrinsic symmetries of a unit cube -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking.UnitCube

theorem verticalRow_eq_frame_vertical (q : UnitCube) (j : Fin 3) :
    q.verticalRow j = q.frame (Pi.single 2 1) j := by
  have h := q.orientation.inner_map_eq_flip
    (EuclideanSpace.single j 1) (EuclideanSpace.single (2 : Fin 3) 1)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h
  simpa [verticalRow, frame, EuclideanSpace.single] using h

theorem sum_sq_verticalRow (q : UnitCube) : ∑ j, q.verticalRow j ^ 2 = 1 := by
  simp only [verticalRow_eq_frame_vertical]
  let e := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  change ∑ j, ((q.orientation.symm e).ofLp j) ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, q.orientation.symm.norm_map]
  simp [e]

/-- Permuting and reversing intrinsic axes changes neither the physical cube nor its
center. Choose the axes so the three vertical components are nonnegative and decreasing. -/
theorem exists_sorted (q : UnitCube) :
    ∃ q' : UnitCube, q'.center = q.center ∧ q'.closedTile = q.closedTile ∧
      (∀ j, 0 ≤ q'.verticalRow j) ∧ Antitone q'.verticalRow := by
  let σ := Tuple.sortDesc fun j => |q.verticalRow j|
  let sign (j : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if 0 ≤ q.verticalRow (σ j) then .refl ℝ ℝ else .neg ℝ
  let e := (LinearIsometryEquiv.piLpCongrRight 2 sign).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)
  let q' : UnitCube := ⟨q.center, e.trans q.orientation⟩
  have hf (v : Point3) (j : Fin 3) :
      q'.frame v j = (sign j).symm (q.frame v (σ j)) := by
    simp [q', frame, e, Equiv.piCongrLeft']
  have hrow (j : Fin 3) : q'.verticalRow j = |q.verticalRow (σ j)| := by
    rw [q'.verticalRow_eq_frame_vertical, hf, ← q.verticalRow_eq_frame_vertical]
    dsimp only [sign]
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    · exact (abs_of_neg (lt_of_not_ge h)).symm
  refine ⟨q', rfl, ?_, fun j => (hrow j).symm ▸ abs_nonneg _, ?_⟩
  · ext p
    have habs (j : Fin 3) : |q'.coord p j| = |q.coord p (σ j)| := by
      change |q'.frame (p - q.center) j| = |q.frame (p - q.center) (σ j)|
      rw [hf]
      dsimp only [sign]
      split_ifs
      · rfl
      · exact abs_neg _
    simp only [mem_closedTile, habs]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · exact fun h j => h (σ j)
  · intro i j hij
    rw [hrow, hrow]
    exact Tuple.antitone_sortDesc (fun j => |q.verticalRow j|) hij

private theorem diagonal_point (q : UnitCube) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    q.center + q.frame.symm (fun _ => t) ∈ q.closedTile := by
  apply mem_closedTile.mpr
  simp only [coord, add_sub_cancel_left, q.frame.apply_symm_apply]
  exact fun _ => ht

theorem height_above_floor (q : UnitCube) (h : ∀ p ∈ q.closedTile, 0 ≤ p 2) :
    (∑ j, q.verticalRow j) / 2 ≤ q.center 2 := by
  have ht := h _ (q.diagonal_point (-(1 / 2)) (by norm_num))
  simp only [Pi.add_apply, q.height_displacement, ← Finset.sum_mul] at ht
  linarith

/-- The heights of the two opposite vertices with all intrinsic coordinates equal.
After sorting the axes these are the bottom and top vertices. -/
theorem height_bounds_of_contained (q : UnitCube) {s : ℝ} (h : q.closedTile ⊆ container s) :
    (∑ j, q.verticalRow j) / 2 ≤ q.center 2 ∧ q.center 2 + (∑ j, q.verticalRow j) / 2 ≤ s := by
  refine ⟨q.height_above_floor (fun _ hp => (h hp).1 2), ?_⟩
  have h₂ := (h (q.diagonal_point (1 / 2) (by norm_num))).2 2
  simp only [Pi.add_apply, q.height_displacement, ← Finset.sum_mul] at h₂
  linarith

end SquarePacking.CubePacking.UnitCube
