module

public import SquarePacking.CubePacking.Geometry.Axes
public import SquarePacking.HypercubePacking.WallFrame
public import SquarePacking.CubePacking.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Orthogonal coordinates, margins and signed permutations of a cube -/

@[expose] public section
noncomputable section

open Matrix Finset Set
open scoped Matrix

namespace SquarePacking.CubePacking.TwentyTwo

abbrev Mat := Matrix Axis Axis ℝ

/-- Rows give the three ambient coordinate directions in the tile's frame. -/
def IsFrame (R : Mat) : Prop := R * Rᵀ = 1

def width (R : Mat) (i : Axis) : ℝ := ∑ j, |R i j|

def margin (R : Mat) (i : Axis) : ℝ := 1 - width R i / 2

/-- Membership of a displacement in the centred unit tile. -/
def Inside (R : Mat) (x y z : ℝ) : Prop :=
  ∀ j, |R 0 j * x + R 1 j * y + R 2 j * z| ≤ 1 / 2

theorem IsFrame.rows {R : Mat} (h : IsFrame R) (i k : Axis) :
    ∑ j, R i j * R k j = if i = k then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun h i) k

theorem IsFrame.cols {R : Mat} (h : IsFrame R) (i k : Axis) :
    ∑ j, R j i * R j k = if i = k then 1 else 0 := by
  have ht := (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp
    ((Matrix.mem_orthogonalGroup_iff Axis ℝ).mpr h)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun ht i) k

theorem frame_of_rows {R : Mat}
    (h : ∀ i k, ∑ j, R i j * R k j = if i = k then 1 else 0) : IsFrame R := by
  ext i k
  exact h i k

theorem IsFrame.row_sq {R : Mat} (h : IsFrame R) (i : Axis) : ∑ j, R i j ^ 2 = 1 := by
  simpa [sq] using h.rows i i

theorem IsFrame.col_sq {R : Mat} (h : IsFrame R) (j : Axis) : ∑ i, R i j ^ 2 = 1 := by
  simpa [sq] using h.cols j j

theorem IsFrame.entry_le {R : Mat} (h : IsFrame R) (i j : Axis) : |R i j| ≤ 1 := by
  have hs := Finset.single_le_sum (s := Finset.univ) (f := fun k => R i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [h.row_sq] at hs
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hs)

theorem IsFrame.margin_bounds {R : Mat} (hr : IsFrame R) (i : Axis) :
    13 / 100 ≤ margin R i ∧ margin R i ≤ 1 / 2 := by
  have hs := hr.row_sq i
  rw [Fin.sum_univ_three] at hs
  unfold margin width
  rw [Fin.sum_univ_three]
  constructor
  · nlinarith only [hs, sq_abs (R i 0), sq_abs (R i 1), sq_abs (R i 2),
      sq_nonneg (|R i 0| - 3 / 5), sq_nonneg (|R i 1| - 3 / 5), sq_nonneg (|R i 2| - 3 / 5)]
  · have h (j : Axis) : R i j ^ 2 ≤ |R i j| := by
      rw [← sq_abs]
      exact sq_le (abs_nonneg _) (hr.entry_le i j)
    linarith only [hs, h 0, h 1, h 2]

theorem IsFrame.margin_nonneg {R : Mat} (h : IsFrame R) (i : Axis) : 0 ≤ margin R i :=
  le_trans (by norm_num) (h.margin_bounds i).1

theorem sum_three {f : Axis → ℝ} {i j k : Axis} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∑ n, f n = f i + f j + f k := by
  have eq : ({i, j, k} : Finset Axis) = Finset.univ := by
    revert hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rw [← eq, sum_insert (by simp [hij, hki.symm]), sum_insert (by simp [hjk]), sum_singleton]
  ring

/-- Complementary minors have the same absolute value as the remaining entry. -/
theorem IsFrame.minor {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j) :
    |R i j * R k l - R i l * R k j| = |R t m| := by
  have u := h.row_sq i
  have v := h.row_sq k
  have uv := h.rows i k
  have w := h.col_sq m
  rw [sum_three hjl hlm hmj] at u v uv
  rw [sum_three hik hkt hti] at w
  simp only [hik, ↓reduceIte] at uv
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  calc
    _ = (R i j ^ 2 + R i l ^ 2) * (R k j ^ 2 + R k l ^ 2) -
        (R i j * R k j + R i l * R k l) ^ 2 := by ring
    _ = (1 - R i m ^ 2) * (1 - R k m ^ 2) - (-(R i m * R k m)) ^ 2 := by
      rw [show R i j ^ 2 + R i l ^ 2 = _ from eq_sub_of_add_eq u,
        show R k j ^ 2 + R k l ^ 2 = _ from eq_sub_of_add_eq v,
        show R i j * R k j + R i l * R k l = -(R i m * R k m) by linarith only [uv]]
    _ = _ := by nlinarith only [w]

theorem IsFrame.reindex {R : Mat} (h : IsFrame R) (p e : Equiv.Perm Axis) :
    IsFrame (R.submatrix p e) := by
  apply frame_of_rows
  intro i k
  simpa only [Matrix.submatrix_apply, Equiv.apply_eq_iff_eq] using
    ((Equiv.sum_comp e fun j => R (p i) j * R (p k) j).trans (h.rows (p i) (p k)))

theorem width_reindex (R : Mat) (p e : Equiv.Perm Axis) (i : Axis) :
    width (R.submatrix p e) i = width R (p i) :=
  Equiv.sum_comp e (fun j => |R (p i) j|)

/-- The orthogonal rows attached to the actual tile model. -/
theorem tile_frame (q : UnitCube) : IsFrame q.heightRow :=
  frame_of_rows q.heightRows_inner

theorem inside_iff_mem (q : UnitCube) (p : Point3) :
    Inside q.heightRow (p 0 - q.center 0) (p 1 - q.center 1) (p 2 - q.center 2) ↔
      p ∈ q.closedTile := by
  rw [UnitCube.mem_closedTile]
  apply forall_congr'
  intro j
  change _ ↔ |HypercubePacking.UnitCube.frame q (p - q.center) j| ≤ _
  rw [HypercubePacking.UnitCube.frame_apply_eq_sum, Fin.sum_univ_three]
  rfl

/-- Express the rows in a new order and reflect any subset of the axes. -/
def signedRows (R : Mat) (p : Equiv.Perm Axis) (s : Axis → ℝ) : Mat :=
  fun i j => s (p i) * R (p i) j

theorem IsFrame.signed_permutation {R : Mat} (hr : IsFrame R) (p : Equiv.Perm Axis)
    {s : Axis → ℝ} (hs : ∀ i, |s i| = 1) : IsFrame (signedRows R p s) := by
  apply frame_of_rows
  intro i k
  calc
    _ = s (p i) * s (p k) * (∑ j, R (p i) j * R (p k) j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold signedRows
      ring
    _ = _ := by
      rw [hr.rows]
      by_cases h : i = k
      · subst k
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, ← sq, ← sq_abs (s (p i)), hs, one_pow]
      · simp [h]

/-- Wall constraints in signed coordinates used to sort a tile's centre. -/
theorem signed_center_bound {q : UnitCube} (hq : q.closedTile ⊆ container 3)
    (p : Equiv.Perm Axis) {s : Axis → ℝ} (hs : ∀ i, |s i| = 1) (i : Axis) :
    |q.center (p i) - 3 / 2| ≤ 1 / 2 + margin (signedRows q.heightRow p s) i := by
  have hb := HypercubePacking.UnitCube.height_center_bounds q hq (p i)
  change width q.heightRow (p i) / 2 ≤ q.center (p i) ∧
    q.center (p i) ≤ 3 - width q.heightRow (p i) / 2 at hb
  have hw : width (signedRows q.heightRow p s) i = width q.heightRow (p i) := by
    simp [width, signedRows, abs_mul, hs]
  rw [margin, hw, abs_le]
  constructor <;> linarith only [hb.1, hb.2]

/-- Return a local hit to the original coordinates of the closed tile. -/
theorem mem_of_signed_inside {q : UnitCube} {a : Point3} (p : Equiv.Perm Axis)
    (s u : Axis → ℝ) (hoff : ∀ i, a (p i) - q.center (p i) = -s (p i) * u i)
    (hit : Inside (signedRows q.heightRow p s) (u 0) (u 1) (u 2)) :
    a ∈ q.closedTile := by
  apply (inside_iff_mem q _).mp
  intro j
  have he : (∑ i, q.heightRow i j * (a i - q.center i)) =
      -(∑ i, signedRows q.heightRow p s i j * u i) := by
    rw [← Equiv.sum_comp p (fun i => q.heightRow i j * (a i - q.center i)),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hoff]
    unfold signedRows
    ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
  rw [he, abs_neg]
  exact hit j

end SquarePacking.CubePacking.TwentyTwo
