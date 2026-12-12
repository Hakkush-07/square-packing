module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Heights and caps of an arbitrarily oriented hypercube -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.UnitCube

variable {d : ℕ}

/-- The coordinates of the physical wall normal in the intrinsic orthonormal frame. -/
def heightRow (q : UnitCube d) (i : Fin d) : Point d := q.frame (Pi.single i 1)

/-- Dotting an intrinsic displacement with the normal gives its physical height. -/
theorem height_displacement (q : UnitCube d) (i : Fin d) (u : Point d) :
    q.frame.symm u i = ∑ j, q.heightRow i j * u j := by
  have h := q.orientation.inner_map_eq_flip
    (WithLp.toLp 2 u) (EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [frame, heightRow, EuclideanSpace.single, dotProduct, mul_comm] using h

/-- The inverse expansion expresses intrinsic components in physical coordinates. -/
theorem frame_apply_eq_sum (q : UnitCube d) (v : Point d) (j : Fin d) :
    q.frame v j = ∑ i, q.heightRow i j * v i :=
  (congrFun (LinearMap.toMatrix'_mulVec q.frame.toLinearMap v) j).symm

theorem heightRows_inner (q : UnitCube d) (i k : Fin d) :
    ∑ j, q.heightRow i j * q.heightRow k j = if i = k then 1 else 0 := by
  rw [← height_displacement, heightRow, q.frame.symm_apply_apply]
  simp [Pi.single_apply]

theorem heightColumns_inner (q : UnitCube d) (j k : Fin d) :
    ∑ i, q.heightRow i j * q.heightRow i k = if j = k then 1 else 0 := by
  have h := q.frame_apply_eq_sum (q.frame.symm (Pi.single k 1)) j
  rw [q.frame.apply_symm_apply] at h
  simpa [height_displacement, Pi.single_apply, eq_comm] using h.symm

theorem sum_sq_heightRow (q : UnitCube d) (i : Fin d) : ∑ j, q.heightRow i j ^ 2 = 1 := by
  simpa [sq] using q.heightRows_inner i i

theorem sum_sq_heightColumn (q : UnitCube d) (j : Fin d) : ∑ i, q.heightRow i j ^ 2 = 1 := by
  simpa [sq] using q.heightColumns_inner j j

theorem height_from_coord (q : UnitCube d) (i : Fin d) (p : Point d) :
    p i - q.center i = ∑ k, q.heightRow i k * q.coord p k := by
  have h := q.height_displacement i (q.coord p)
  rwa [coord, q.frame.symm_apply_apply] at h

theorem coord_add_smul (q : UnitCube d) (p v : Point d) (t : ℝ) :
    q.coord (p + t • v) = q.coord p + t • q.frame v := by
  rw [coord, show p + t • v - q.center = (p - q.center) + t • v by abel, map_add, map_smul]
  rfl

/-- The height of the center of the bottom facet corresponding to axis `j`,
plus half its vertical width. It vanishes exactly at an aligned, seated facet. -/
def wallHeight (q : UnitCube d) (i j : Fin d) : ℝ :=
  q.center i + (∑ k, |q.heightRow i k|)/2 - |q.heightRow i j|

/-- The cap above a specified height is the corresponding half-space of the
standard unit cube in intrinsic coordinates. -/
theorem volume_height_mem (q : UnitCube d) (i : Fin d) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (q.closedTile ∩ {p | p i ∈ S}) =
      volume (Icc (fun _ : Fin d => -(1 / 2 : ℝ)) (fun _ => 1 / 2) ∩
        {u | q.center i + ∑ j, q.heightRow i j * u j ∈ S}) := by
  let H := Icc (fun _ : Fin d => -(1 / 2 : ℝ)) (fun _ => 1 / 2) ∩
    {u | q.center i + ∑ j, q.heightRow i j * u j ∈ S}
  have hm : MeasurableSet H := measurableSet_Icc.inter (hS.preimage (by fun_prop))
  rw [← q.measurePreserving_coord.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext p
  apply and_congr_right'
  change p i ∈ S ↔ q.center i + ∑ j, q.heightRow i j * q.coord p j ∈ S
  rw [← q.height_from_coord, add_sub_cancel]

/-- The minimum physical height is reached at the intrinsic vertex selected by
the signs of the normal components. -/
theorem exists_lowest_vertex (q : UnitCube d) (i : Fin d) :
    ∃ p ∈ q.closedTile, p i = q.center i - (∑ j, |q.heightRow i j|) / 2 ∧
      ∀ y ∈ q.closedTile, p i ≤ y i := by
  classical
  let u : Point d := fun j => if 0 ≤ q.heightRow i j then -(1/2) else 1/2
  let p := q.frame.symm u + q.center
  have hcoord : q.coord p = u := by simp [p,coord]
  have hp : p ∈ q.closedTile := mem_closedTile.mpr fun j => by
    rw [hcoord]; dsimp [u]; split <;> norm_num
  have hterm (j : Fin d) : q.heightRow i j * u j = -(|q.heightRow i j| / 2) := by
    dsimp [u]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge] <;> ring
  have he : p i = q.center i - (∑ j, |q.heightRow i j|) / 2 := by
    change q.frame.symm u i + q.center i = _
    rw [q.height_displacement, Finset.sum_congr rfl fun j _ => hterm j,
      Finset.sum_neg_distrib, ← Finset.sum_div]; ring
  refine ⟨p,hp,he,?_⟩
  intro y hy
  have h := q.height_from_coord i y
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => show
      -(|q.heightRow i j|/2) ≤ q.heightRow i j * q.coord y j by
    have ht := mul_le_mul_of_nonneg_left (mem_closedTile.mp hy j) (abs_nonneg (q.heightRow i j))
    have ha := neg_abs_le (q.heightRow i j * q.coord y j)
    rw [abs_mul] at ha
    linarith
  rw [Finset.sum_neg_distrib, ← Finset.sum_div] at hs
  linarith

/-- A cube centered within one unit of the floor has vertical extent at most two.
Its largest normal component is at least one half in every dimension. -/
theorem wall_orientation (q : UnitCube d) (i : Fin d)
    (hf : ∀ p ∈ q.closedTile, 0 ≤ p i) (hc : q.center i ≤ 1) :
    (∑ j, |q.heightRow i j|) ≤ 2 ∧ ∃ s, 1/2 ≤ |q.heightRow i s| := by
  obtain ⟨p,hp,he,_⟩ := q.exists_lowest_vertex i
  have hh : (∑ j, |q.heightRow i j|) ≤ 2 := by linarith [hf p hp]
  refine ⟨hh,?_⟩
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |q.heightRow i j|)
    Finset.univ_nonempty
  refine ⟨j,?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_right (hj k (Finset.mem_univ _)) (abs_nonneg (q.heightRow i k))
  simp only [← sq, sq_abs, ← Finset.mul_sum, sum_sq_heightRow] at hs
  nlinarith only [hs,mul_nonneg (abs_nonneg (q.heightRow i j)) (sub_nonneg.mpr hh)]

end SquarePacking.HypercubePacking.UnitCube
