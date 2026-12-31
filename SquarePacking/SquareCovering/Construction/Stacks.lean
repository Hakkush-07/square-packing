module

public import SquarePacking.SquareCovering.Construction.Regions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rotated grids, tilted stacks and their common closed parallelogram -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

/-- A rectangular grid in the frame whose first axis is parallel to `(1,a)`. -/
def block (a b u v w h : ℝ) : Region := fun x y =>
  (x + a * y) / b ∈ Icc u (u + w) ∧ (y - a * x) / b ∈ Icc v (v + h)

theorem Build.rotated {A : Set ℝ} {a b : ℝ} (ha : Real.arctan a ∈ A)
    (hb : 0 < b) (sq : b ^ 2 = 1 + a ^ 2) (u v : ℝ)
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    Build A (w * (h : ℝ)) (block a b u v w h) := by
  let q : UnitSquare := ⟨(0, 0), Real.arctan a⟩
  let f (i : Fin w × Fin h) : UnitSquare :=
    ⟨q.verticalLine (u + i.1.val + 1 / 2) (v + i.2.val + 1 / 2), q.angle⟩
  refine Build.family f (by simp) (fun _ => ha) ?_
  intro x y p
  let X := (x + a * y) / b
  let Y := (y - a * x) / b
  obtain ⟨i, hi, hi'⟩ := grid_interval hw (x := X - u)
    ⟨sub_nonneg.mpr p.1.1, sub_le_iff_le_add'.mpr p.1.2⟩
  obtain ⟨j, hj, hj'⟩ := grid_interval hh (x := Y - v)
    ⟨sub_nonneg.mpr p.2.1, sub_le_iff_le_add'.mpr p.2.2⟩
  have frame : q.coord (x, y) = (X, Y) := by
    ext <;> simp only [q, UnitSquare.coord, X, Y, Real.cos_arctan, Real.sin_arctan,
      ← sq, Real.sqrt_sq hb.le] <;> ring
  have shift : (f (i, j)).coord (x, y) =
      (X - (u + i.val + 1 / 2), Y - (v + j.val + 1 / 2)) := by
    rw [← (show (q.coord (x, y)).1 = X from congrArg Prod.fst frame),
      ← (show (q.coord (x, y)).2 = Y from congrArg Prod.snd frame)]
    have e := q.coord_verticalLine (u + i.val + 1 / 2) (v + j.val + 1 / 2)
    ext
    · have e₁ := congrArg Prod.fst e
      simp only [f, UnitSquare.coord] at e₁ ⊢
      linear_combination -e₁
    · have e₂ := congrArg Prod.snd e
      simp only [f, UnitSquare.coord] at e₂ ⊢
      linear_combination -e₂
  refine ⟨(i, j), ?_⟩
  simp only [UnitSquare.closedTile, mem_preimage, shift, mem_prod, mem_Icc]
  constructor <;> constructor <;> linarith

/-- A strip between horizontal translates of the line `x = z y`. -/
def strip (z l r a h : ℝ) : Region := fun x y =>
  x - z * y ∈ Icc l r ∧ y ∈ Icc a (a + h)

/-- Consecutive stacks cover the whole strip. At the far edge of
each stack the vertical loss is exactly `z / β`. -/
theorem Build.stacks {A : Set ℝ} {z β H : ℝ} (ha : Real.arctan (-z) ∈ A)
    (hz : 0 ≤ z) (hb : 0 < β) (sq : β ^ 2 = 1 + z ^ 2)
    (l a : ℝ) {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) (height : β * H + z ≤ m) :
    Build A (J * (m : ℝ)) (strip z l (l + J * β) a H) := by
  let R (i : ℕ) := block (-z) β (l / β + i) (β * a + z * (l / β + i)) 1 m
  have rows : ∀ i < J, Build A (m + 0 * (i : ℝ)) (R i) := by
    intro i _
    simpa [R] using Build.rotated ha hb (by rw [neg_sq, sq]) (l / β + i)
      (β * a + z * (l / β + i)) (by decide : 0 < 1) hm
  refine (Build.layers J m 0 R rows).mono (by simp) ?_
  rintro x y ⟨⟨hl, hr⟩, h₁, h₂⟩
  have span : (x - z * y) / β ∈ Icc (l / β) (l / β + J) := by
    refine ⟨div_le_div_of_nonneg_right hl hb.le, ?_⟩
    rw [div_le_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne']
    exact hr
  obtain ⟨i, hi, hi'⟩ := grid_interval hJ (x := (x - z * y) / β - l / β)
    ⟨sub_nonneg.mpr span.1, sub_le_iff_le_add'.mpr span.2⟩
  refine ⟨i.val, i.isLt, ?_⟩
  have eq : (y - -z * x) / β = β * y + z * ((x - z * y) / β) := by
    field_simp
    linear_combination -y * sq
  rw [neg_mul] at eq
  simp only [R, block, neg_mul, ← sub_eq_add_neg, eq, mem_Icc]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hi hz, mul_le_mul_of_nonneg_left h₁ hb.le]
  · linarith only [mul_le_mul_of_nonneg_left hi' hz, mul_le_mul_of_nonneg_left h₂ hb.le,
      height]

end SquarePacking.SquareCovering.Construction
