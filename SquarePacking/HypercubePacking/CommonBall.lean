module

public import SquarePacking.HypercubePacking.CommonBall.Columns
public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.HypercubePacking.WallFrame
import Mathlib.Tactic.Linarith

/-! # A common ball for unit hypercubes in every dimension

For sides up to 38/25, every contained unit cube contains the Euclidean ball of
radius `1 - L/2` about the centre. The radius is sharp, and the resulting obstruction
to packing two cubes is uniform in the dimension.
-/

@[expose] public section
noncomputable section

open Finset Set

namespace SquarePacking.HypercubePacking

variable {d : ℕ} {L : ℝ}

/-- A Euclidean ball in the physical coordinates of the container `[0,L]^d`. -/
def centralBall (d : ℕ) (L r : ℝ) : Set (Point d) :=
  {p | ‖(WithLp.toLp 2 (p - fun _ => L / 2) : Euclidean d)‖ ≤ r}

namespace UnitCube

variable (q : UnitCube d)

private theorem row_orthogonal {i k : Fin d} (hik : i ≠ k) :
    ∑ j, q.heightRow i j * q.heightRow k j = 0 := by
  rw [← height_displacement, heightRow, q.frame.symm_apply_apply]
  simp [hik]

private theorem col_orthogonal {x y : Fin d} (hxy : x ≠ y) :
    ∑ i, q.heightRow i x * q.heightRow i y = 0 := by
  have h := q.frame_apply_eq_sum (q.frame.symm (Pi.single y 1)) x
  rw [q.frame.apply_symm_apply] at h
  simpa [height_displacement, Pi.single_apply, hxy, Ne.symm hxy] using h.symm

/-- Flip each physical coordinate row so that column `x` is nonnegative. -/
private def reflectedFrame (hq : q.closedTile ⊆ container d L) (hL : L ≤ 38 / 25)
    (x : Fin d) : CommonBall.Frame d where
  a i j := q.inwardSign i x * q.heightRow i j
  row i := by
    simp only [mul_pow, pow_two (q.inwardSign i x), q.inwardSign_sq, one_mul, q.sum_sq_heightRow]
  col j := by
    simp only [mul_pow, pow_two (q.inwardSign _ x), q.inwardSign_sq, one_mul, q.sum_sq_heightColumn]
  rows := by
    intro i k hik
    calc
      _ = ∑ j, (q.inwardSign i x * q.inwardSign k x) * (q.heightRow i j * q.heightRow k j) :=
        sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [← mul_sum, q.row_orthogonal hik, mul_zero]
  cols := by
    intro y z hyz
    calc
      _ = ∑ i, (q.inwardSign i x * q.inwardSign i x) * (q.heightRow i y * q.heightRow i z) :=
        sum_congr rfl fun i _ => by ring
      _ = 0 := by simp only [q.inwardSign_sq, one_mul, q.col_orthogonal hyz]
  width i := by
    simp only [abs_mul, q.abs_inwardSign, one_mul]
    obtain ⟨ha, hb⟩ := q.height_center_bounds hq i
    linarith

/-- In intrinsic coordinates the container centre is at most `(L-1)/2` from
the centre of any contained unit cube along each of its axes. -/
theorem abs_coord_container_center (hq : q.closedTile ⊆ container d L)
    (hL : L ≤ 38 / 25) (j : Fin d) :
    |q.coord (fun _ => L / 2) j| ≤ (L - 1) / 2 := by
  have hn (i) : 0 ≤ (q.reflectedFrame hq hL j).a i j := by
    change 0 ≤ q.inwardSign i j * q.heightRow i j
    rw [q.inwardSign_mul_heightRow]
    exact abs_nonneg _
  have hs := (q.reflectedFrame hq hL j).slack hn hL
  simp only [reflectedFrame, inwardSign_mul_heightRow, abs_mul, abs_inwardSign, one_mul] at hs
  rw [coord, frame_apply_eq_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |q.heightRow i j| * (L - ∑ k, |q.heightRow i k|) / 2 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, Pi.sub_apply, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      obtain ⟨ha, hb⟩ := q.height_center_bounds hq i
      rw [abs_le]
      constructor <;> linarith
    _ ≤ (L - 1) / 2 := by rw [← sum_div]; linarith

/-- Every allowed orientation contains the same closed Euclidean ball. -/
theorem common_ball (hq : q.closedTile ⊆ container d L) (hL : L ≤ 38 / 25) :
    centralBall d L (1 - L / 2) ⊆ q.closedTile := by
  intro p hp
  let c : Point d := fun _ => L / 2
  let v : Euclidean d := WithLp.toLp 2 (p - c)
  have hv : ‖v‖ ≤ 1 - L / 2 := hp
  apply mem_closedTile.mpr
  intro j
  have h : |q.frame (p - c) j| ≤ 1 - L / 2 := by
    exact (PiLp.norm_apply_le (q.orientation.symm v) j).trans
      ((q.orientation.symm.norm_map v).le.trans hv)
  have he : q.coord p j = q.frame (p - c) j + q.coord c j := by
    simp only [coord, ← Pi.add_apply, ← map_add, sub_add_sub_cancel]
  rw [he]
  have hc : |q.coord c j| ≤ (L - 1) / 2 := q.abs_coord_container_center hq hL j
  exact (abs_add_le _ _).trans (by linarith only [h, hc])

theorem container_center_mem_openTile (hq : q.closedTile ⊆ container d L)
    (hL : L ≤ 38 / 25) : (fun _ => L / 2) ∈ q.openTile := by
  apply mem_openTile.mpr
  intro j
  exact (q.abs_coord_container_center hq hL j).trans_lt (by linarith)

end UnitCube

/-- A unit cube against the walls witnesses sharpness of the common radius. -/
theorem common_ball_iff [NeZero d] (h₁ : 1 ≤ L) (hL : L ≤ 38 / 25) (r : ℝ) :
    (∀ q : UnitCube d, q.closedTile ⊆ container d L → centralBall d L r ⊆ q.closedTile) ↔
      r ≤ 1 - L / 2 := by
  constructor
  · intro h
    by_contra! hr
    let q : UnitCube d := ⟨fun _ => 1 / 2, LinearIsometryEquiv.refl ℝ (Euclidean d)⟩
    have coord_eq (p : Point d) (i : Fin d) : q.coord p i = p i - 1 / 2 := rfl
    have hq : q.closedTile ⊆ container d L := by
      intro p hp
      have ha (i : Fin d) : |p i - 1 / 2| ≤ 1 / 2 := by
        rw [← coord_eq]
        exact UnitCube.mem_closedTile.mp hp i
      change (∀ i, 0 ≤ p i) ∧ ∀ i, p i ≤ L
      constructor <;> intro i <;> linarith [(abs_le.mp (ha i)).1, (abs_le.mp (ha i)).2]
    let c : Point d := fun _ => L / 2
    let p : Point d := Pi.single (0 : Fin d) r + c
    have hp : p ∈ centralBall d L r := by
      simp only [centralBall, mem_ofPred_eq, p, c, add_sub_cancel_right]
      change ‖EuclideanSpace.single (0 : Fin d) r‖ ≤ r
      simp [abs_of_nonneg (show 0 ≤ r by linarith)]
    have ha := UnitCube.mem_closedTile.mp (h q hq hp) 0
    simp only [coord_eq, p, c, Pi.add_apply, Pi.single_eq_same] at ha
    linarith [(abs_le.mp ha).2]
  · intro hr q hq p hp
    exact q.common_ball hq hL (show p ∈ centralBall d L (1 - L / 2) from
      le_trans (show ‖(WithLp.toLp 2 (p - fun _ => L / 2) : Euclidean d)‖ ≤ r from hp) hr)

/-- The container centre is interior to every tile, even at the endpoint. -/
theorem Packing.subsingleton_of_side_le {ι : Type*} (P : Packing d ι L) (hL : L ≤ 38 / 25) :
    Subsingleton ι := by
  refine ⟨fun i j => by
    by_contra hij
    exact Set.disjoint_left.mp (P.disjoint hij)
      ((P.tile i).container_center_mem_openTile (P.contained i) hL)
      ((P.tile j).container_center_mem_openTile (P.contained j) hL)⟩

/-- Exactly one tile fits for every side in the indicated interval. -/
theorem packingNumber_eq_one_of_side_le (d : ℕ) (h₁ : 1 ≤ L) (hL : L ≤ 38 / 25) :
    packingNumber d L = 1 := by
  obtain ⟨P⟩ := packingNumber_attained d L
  have := P.subsingleton_of_side_le hL
  have hu : packingNumber d L ≤ 1 := by
    simpa using Fintype.card_le_one_iff_subsingleton.mpr this
  have hm : (1 : ℝ) ∈ feasibleSides d 1 := by
    simpa using integer_mem_feasibleSides (d := d) (k := 1) (n := 1) (by simp)
  obtain ⟨_, ⟨Q⟩⟩ := hm
  let Q' : Packing d (Fin 1) L :=
    { Q with contained := fun i => (Q.contained i).trans (Icc_subset_Icc le_rfl fun _ => h₁) }
  exact le_antisymm hu (by simpa using Q'.card_le_packingNumber (by linarith))

/-- The minimum side for two independently rotated unit cubes is at least 1.52. -/
theorem minimumSide_two_cubes (d : ℕ) [NeZero d] : (38 : ℝ) / 25 ≤ minimumSide d 2 := by
  by_contra! h
  obtain ⟨L, ⟨_, ⟨P⟩⟩, hL⟩ := minimumSide_lt_iff.mp h
  exact (by decide : (0 : Fin 2) ≠ 1) ((P.subsingleton_of_side_le hL.le).elim 0 1)

/-- The same bound holds uniformly over all positive dimensions. -/
theorem inf_minimumSide_two_cubes :
    (38 : ℝ) / 25 ≤ ⨅ n : ℕ, minimumSide (n + 1) 2 :=
  le_ciInf fun _ => minimumSide_two_cubes _

end SquarePacking.HypercubePacking
