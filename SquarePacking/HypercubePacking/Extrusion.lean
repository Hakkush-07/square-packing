module

public import SquarePacking.HypercubePacking.Basic

/-! # Extruding a unit cube through one unit of thickness -/

public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking.UnitCube

variable {d : ℕ}

private def extendMap (e : Euclidean d ≃ₗᵢ[ℝ] Euclidean d) (v : Euclidean (d + 1)) :
    Euclidean (d + 1) :=
  WithLp.toLp 2 (Fin.cons (v 0) (e (WithLp.toLp 2 fun j => v j.succ)).ofLp)

private theorem extend_zero (e : Euclidean d ≃ₗᵢ[ℝ] Euclidean d) (v : Euclidean (d + 1)) :
    extendMap e v 0 = v 0 := rfl

private theorem extend_succ (e : Euclidean d ≃ₗᵢ[ℝ] Euclidean d) (v : Euclidean (d + 1))
    (j : Fin d) : extendMap e v j.succ = e (WithLp.toLp 2 fun k => v k.succ) j := by
  simp [extendMap]

private theorem extend_inverse (e : Euclidean d ≃ₗᵢ[ℝ] Euclidean d) (v : Euclidean (d + 1)) :
    extendMap e.symm (extendMap e v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [extend_succ, WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]

private def extendOrientation (e : Euclidean d ≃ₗᵢ[ℝ] Euclidean d) :
    Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1) where
  toFun := extendMap e
  invFun := extendMap e.symm
  left_inv := extend_inverse e
  right_inv := extend_inverse e.symm
  map_add' u v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [PiLp.add_apply, extend_succ]
      exact congrArg (fun w : Euclidean d => w j) (e.map_add
        (WithLp.toLp 2 fun k => u k.succ) (WithLp.toLp 2 fun k => v k.succ))
  map_smul' a v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [PiLp.smul_apply, extend_succ]
      exact congrArg (fun w : Euclidean d => w j)
        (e.map_smul a (WithLp.toLp 2 fun k => v k.succ))
  norm_map' v := by
    have h := congrArg (fun r : ℝ => r ^ 2)
      (e.norm_map (WithLp.toLp 2 fun k => v k.succ))
    simp only [EuclideanSpace.real_norm_sq_eq] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    exact congrArg (fun a => v 0 ^ 2 + a) h

/-- The product of a tile with the interval from height z to height z+1. -/
def extrude (q : UnitCube d) (z : ℝ) : UnitCube (d + 1) where
  center := Fin.cons (z + 1 / 2) q.center
  orientation := extendOrientation q.orientation

private theorem coord_extrude (q : UnitCube d) (z : ℝ) (p : Point (d + 1)) :
    (q.extrude z).coord p = Fin.cons (p 0 - (z + 1 / 2)) (q.coord (fun j => p j.succ)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (extendMap q.orientation.symm _).ofLp j.succ = _
    rw [extend_succ]
    simp only [extrude, coord, frame, Fin.cons_succ, ContinuousLinearEquiv.trans_apply,
      PiLp.continuousLinearEquiv_apply, PiLp.continuousLinearEquiv_symm_apply,
      map_sub, PiLp.sub_apply, Pi.sub_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact congrArg (fun w : Euclidean d => w j)
      (q.orientation.symm.map_sub (WithLp.toLp 2 fun k => p k.succ) (WithLp.toLp 2 q.center))

theorem mem_closedTile_extrude {q : UnitCube d} {z : ℝ} {p : Point (d + 1)} :
    p ∈ (q.extrude z).closedTile ↔ p 0 ∈ Icc z (z + 1) ∧ (fun j => p j.succ) ∈ q.closedTile := by
  simp only [mem_closedTile, coord_extrude, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    mem_Icc]
  apply and_congr_left'
  rw [abs_le]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem mem_openTile_extrude {q : UnitCube d} {z : ℝ} {p : Point (d + 1)} :
    p ∈ (q.extrude z).openTile ↔ p 0 ∈ Ioo z (z + 1) ∧ (fun j => p j.succ) ∈ q.openTile := by
  simp only [mem_openTile, coord_extrude, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    mem_Ioo]
  apply and_congr_left'
  rw [abs_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

end SquarePacking.HypercubePacking.UnitCube
