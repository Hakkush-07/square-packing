module

public import SquarePacking.HypercubePacking.WallCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Normal and tangential components at a wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking.UnitCube

variable {d : ℕ} (q : UnitCube d)

theorem frame_apply_eq_sum (v : Point d) (j : Fin d) :
    q.frame v j = ∑ i, q.heightRow i j * v i :=
  (congrFun (LinearMap.toMatrix'_mulVec q.frame.toLinearMap v) j).symm

theorem abs_heightRow_le_one (i j : Fin d) : |q.heightRow i j| ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => q.heightRow i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  simpa only [sq_abs, one_pow, q.sum_sq_heightRow] using h

theorem sum_sq_heightColumn (j : Fin d) : ∑ i, q.heightRow i j ^ 2 = 1 := by
  let e := EuclideanSpace.single j (1:ℝ)
  have h := congrArg (· ^ 2) (q.orientation.norm_map e)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  have hval (i : Fin d) : (q.orientation e).ofLp i = q.heightRow i j := by
    change q.frame.symm (Pi.single j 1) i = _
    simp [q.height_displacement, Pi.single_apply]
  simpa [hval,e] using h

/-- Sum of the absolute components along a wall normal other than the
intrinsic axis designated as the inward axis. -/
def residualWidth (i j : Fin d) : ℝ := ∑ k ∈ Finset.univ.erase j, |q.heightRow i k|

theorem residualWidth_nonneg (i j : Fin d) : 0 ≤ q.residualWidth i j :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sum_abs_eq_width (i j : Fin d) :
    ∑ k, |q.heightRow i k| = |q.heightRow i j| + q.residualWidth i j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

theorem abs_le_residualWidth (i j k : Fin d) (h : k ≠ j) :
    |q.heightRow i k| ≤ q.residualWidth i j :=
  Finset.single_le_sum (f := fun l => |q.heightRow i l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem one_le_sum_abs_heightRow (i : Fin d) : 1 ≤ ∑ k, |q.heightRow i k| := by
  rw [← q.sum_sq_heightRow i]
  apply Finset.sum_le_sum
  intro k _
  have h := mul_le_mul_of_nonneg_right (q.abs_heightRow_le_one i k) (abs_nonneg (q.heightRow i k))
  simpa only [← sq,sq_abs,one_mul] using h

theorem signed_column_error (i j k : Fin d) (hk : k ≠ i) :
    |q.heightRow k j| ≤ q.residualWidth i j := by
  have hc := Finset.single_le_sum (s := Finset.univ.erase i) (f := fun l => q.heightRow l j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  have hcol := Finset.add_sum_erase Finset.univ (fun l => q.heightRow l j ^ 2) (Finset.mem_univ i)
  have hrow := Finset.add_sum_erase Finset.univ (fun l => q.heightRow i l ^ 2) (Finset.mem_univ j)
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase j)
    (f := fun l => |q.heightRow i l|) fun _ _ => abs_nonneg _
  simp only [sq_abs] at hsum
  rw [q.sum_sq_heightColumn] at hcol
  rw [q.sum_sq_heightRow] at hrow
  apply (sq_le_sq₀ (abs_nonneg _) (q.residualWidth_nonneg ..)).mp
  rw [sq_abs]; unfold residualWidth; linarith

theorem height_center_bounds {x : ℝ} (hq : q.closedTile ⊆ container d x) (i : Fin d) :
    (∑ k, |q.heightRow i k|)/2 ≤ q.center i ∧ q.center i ≤ x-(∑ k, |q.heightRow i k|)/2 := by
  obtain ⟨p,hp,he,_⟩ := q.exists_lowest_vertex i
  have hr : q.center + q.center - p ∈ q.closedTile := by
    have h : q.coord (q.center + q.center - p) = -q.coord p := by
      simp only [coord, show q.center + q.center - p - q.center = -(p - q.center) by abel, map_neg]
    simpa only [mem_closedTile,h,Pi.neg_apply,abs_neg] using mem_closedTile.mp hp
  have hlo := (hq hp).1 i
  have hhi := (hq hr).2 i
  change (0:ℝ) ≤ p i at hlo
  change q.center i+q.center i-p i ≤ x at hhi
  constructor <;> linarith

theorem residualWidth_le_wallHeight {x : ℝ} (hq : q.closedTile ⊆ container d x) (i j : Fin d) :
    q.residualWidth i j ≤ q.wallHeight i j := by
  have h := (q.height_center_bounds hq i).1
  rw [q.sum_abs_eq_width i j] at h
  rw [wallHeight,q.sum_abs_eq_width i j]
  linarith

theorem abs_frame_le_of_coords {v : Point d} {B : ℝ} (hv : ∀ i, |v i| ≤ B) (j : Fin d) :
    |q.frame v j| ≤ d*B := by
  rw [q.frame_apply_eq_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (q.abs_heightRow_le_one i j)).trans (hv i)
    _ = _ := by simp

/-- An intrinsic axis with its sign chosen to point into the container. -/
def inwardSign (i j : Fin d) : ℝ := if q.heightRow i j < 0 then -1 else 1

theorem abs_inwardSign (i j : Fin d) : |q.inwardSign i j| = 1 := by
  unfold inwardSign; split <;> norm_num

theorem inwardSign_sq (i j : Fin d) : q.inwardSign i j * q.inwardSign i j = 1 := by
  unfold inwardSign; split <;> norm_num

theorem inwardSign_mul_heightRow (i j : Fin d) :
    q.inwardSign i j * q.heightRow i j = |q.heightRow i j| := by
  unfold inwardSign
  split_ifs with h <;> simp [abs_of_neg,abs_of_nonneg,h,le_of_not_gt]

def inwardAxis (i j : Fin d) : Point d :=
  q.inwardSign i j • q.frame.symm (Pi.single j 1)

theorem inwardAxis_apply (i j k : Fin d) :
    q.inwardAxis i j k = q.inwardSign i j * q.heightRow k j := by
  simp [inwardAxis, q.height_displacement, Pi.single_apply]

theorem inwardAxis_height (i j : Fin d) : q.inwardAxis i j i = |q.heightRow i j| := by
  rw [inwardAxis_apply,inwardSign_mul_heightRow]

theorem abs_inwardAxis_apply (i j k : Fin d) : |q.inwardAxis i j k| ≤ 1 := by
  rw [inwardAxis_apply,abs_mul,abs_inwardSign,one_mul]
  exact q.abs_heightRow_le_one ..

theorem abs_frame_inwardAxis (q' : UnitCube d) (i j k : Fin d) :
    |q.frame (q'.inwardAxis i j) k| ≤ 1 := by
  let v : Euclidean d := WithLp.toLp 2 (q'.inwardAxis i j)
  have hv : ‖v‖ = 1 := by
    change ‖q'.inwardSign i j • q'.orientation (EuclideanSpace.single j (1:ℝ))‖ = 1
    rw [norm_smul,q'.orientation.norm_map, Real.norm_eq_abs, q'.abs_inwardSign]; simp
  exact (PiLp.norm_apply_le (q.orientation.symm v) k).trans_eq
    ((q.orientation.symm.norm_map v).trans hv)

theorem exists_axis_height (i : Fin d) : ∃ j, 1 ≤ d * |q.heightRow i j| := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => |q.heightRow i k|)
    Finset.univ_nonempty
  refine ⟨j,(q.one_le_sum_abs_heightRow i).trans ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ => hj k (Finset.mem_univ k)

theorem height_from_coord (i : Fin d) (p : Point d) :
    p i - q.center i = ∑ k, q.heightRow i k * q.coord p k := by
  have h := q.height_displacement i (q.coord p)
  rwa [coord, q.frame.symm_apply_apply] at h

theorem residual_sum_bound (i j : Fin d) (v : Point d) {b : ℝ}
    (hv : ∀ k, k ≠ j → |v k| ≤ b) :
    |∑ k ∈ Finset.univ.erase j, q.heightRow i k * v k| ≤ b * q.residualWidth i j := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold residualWidth
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv k (Finset.mem_erase.mp hk).1) (abs_nonneg _)

/-- A direction with large positive wall component also points into any almost
horizontal facet. The error is linear in the residual width of its normal. -/
theorem inward_component_lower (i j : Fin d) {v : Point d} (hv : ∀ k, |v k| ≤ 1) :
    v i - (d+1) * q.residualWidth i j ≤ q.inwardSign i j * q.frame v j := by
  let s := Finset.univ.erase i
  let t := q.residualWidth i j
  let A := ∑ k ∈ s, q.heightRow k j * v k
  have hab : |A| ≤ d*t := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ s, t := Finset.sum_le_sum fun k hk => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hv k)).trans
          (q.signed_column_error i j k (Finset.mem_erase.mp hk).1)
      _ ≤ d*t := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        gcongr
        · exact q.residualWidth_nonneg ..
        · exact_mod_cast (show s.card ≤ d by simpa using Finset.card_le_univ s)
  have hA : |q.inwardSign i j * A| ≤ d*t := by simpa [abs_mul,q.abs_inwardSign] using hab
  have h₁ := q.one_le_sum_abs_heightRow i
  rw [q.sum_abs_eq_width i j] at h₁
  have hmain := mul_nonneg (sub_nonneg.mpr (q.abs_heightRow_le_one i j))
    (sub_nonneg.mpr (le_trans (le_abs_self _) (hv i)))
  rw [q.frame_apply_eq_sum v j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  change _ ≤ q.inwardSign i j * (q.heightRow i j * v i + A)
  rw [mul_add, ← mul_assoc,q.inwardSign_mul_heightRow]
  change v i-(_+1)*t ≤ _
  change 1 ≤ _ + t at h₁
  linarith only [hmain,h₁,(abs_le.mp hA).1]

theorem coord_add_smul (p v : Point d) (t : ℝ) :
    q.coord (p+t • v) = q.coord p + t • q.frame v := by
  rw [coord,show p+t • v-q.center = (p-q.center)+t • v by abel,map_add,map_smul]; rfl

private theorem coord_along_axis (p : Point d) (t : ℝ) (i j k : Fin d) :
    q.coord (p+t • q.inwardAxis i j) k =
      q.coord p k + (if k = j then t*q.inwardSign i j else 0) := by
  rw [q.coord_add_smul]
  simp only [inwardAxis,map_smul,q.frame.apply_symm_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : k = j <;> simp [h]

/-- A second tile containing a near-floor point can travel forward along any
upward intrinsic axis until it reaches the opposite facet. -/
theorem advance_from_floor {p : Point d} (hp : p ∈ q.openTile) (i j : Fin d)
    (floor : ∀ y ∈ q.closedTile, 0 ≤ y i) {D H : ℝ} (hD : 0 ≤ D)
    (haxis : 1 ≤ D * |q.heightRow i j|) (hH : p i ≤ H) (hsize : 4 * D * H < 1) :
    p + (3 * D * H) • q.inwardAxis i j ∈ q.openTile := by
  let e := q.inwardSign i j
  let back := e*q.coord p j + 1/2
  have hc : |e*q.coord p j| < 1/2 := by
    rw [abs_mul,q.abs_inwardSign,one_mul]; exact mem_openTile.mp hp j
  have hback : 0 < back := by dsimp [back]; linarith [(abs_lt.mp hc).1]
  have hsign : e*e = 1 := q.inwardSign_sq i j
  have step (t : ℝ) : e*q.coord (p+t • q.inwardAxis i j) j = e*q.coord p j + t := by
    rw [q.coord_along_axis,ite_eq_left rfl]
    change _ * (_ + t*e) = _
    nlinarith only [congrArg (t * ·) hsign]
  have habs (y : Point d) : |e*q.coord y j| = |q.coord y j| := by
    rw [abs_mul,q.abs_inwardSign,one_mul]
  have hb : p + (-back) • q.inwardAxis i j ∈ q.closedTile := by
    apply mem_closedTile.mpr
    intro k
    by_cases hk : k = j
    · subst k; rw [← habs,step]; dsimp [back]; rw [abs_le]; constructor <;> linarith
    · rw [q.coord_along_axis,ite_eq_right hk,add_zero]; exact (mem_openTile.mp hp k).le
  have hbot := floor _ hb
  change 0 ≤ p i+(-back)*q.inwardAxis i j i at hbot
  rw [q.inwardAxis_height] at hbot
  have hback' : back ≤ D*H := by
    nlinarith only [mul_le_mul_of_nonneg_left hH hD,mul_nonneg hD hbot,
      mul_le_mul_of_nonneg_left haxis hback.le]
  apply mem_openTile.mpr
  intro k
  by_cases hk : k = j
  · subst k; rw [← habs,step,abs_lt]; dsimp [back] at hback'
    constructor <;> nlinarith only [hsize,hback', (abs_lt.mp hc).1, hback.le.trans hback']
  · rw [q.coord_along_axis,ite_eq_right hk,add_zero]; exact mem_openTile.mp hp k

end SquarePacking.HypercubePacking.UnitCube
