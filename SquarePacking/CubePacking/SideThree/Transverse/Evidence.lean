module

public import SquarePacking.CubePacking.SideThree.Transverse.Frame

/-! # Passing two geometric misses to the orientation test -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch Nineteen

def Miss (R : Mat) (u y z : ℝ) :=
  ∃ i, 1 / 2 < |R 0 i * u + R 1 i * y| + |R 2 i| * z

theorem miss_of_outside {R : Mat} {u y z : ℝ} (h : ¬ Inside R u y z) :
    Miss R u y |z| := by
  obtain ⟨i, hi⟩ : ∃ i, 1 / 2 < |slab R u y z i| := by simpa [Inside, slab] using h
  exact ⟨i, hi.trans_le (by rw [← abs_mul]; exact abs_add_le ..)⟩

structure Evidence (R : Mat) (u y z : ℝ) : Prop where
  frame : IsFrame R
  centre : Centre (500 * u) (500 * y) (500 * z)
  wall : u ≤ margin R 0
  face : Miss R u y z
  shift : Miss R (u - 1 / 10) (y - 1 / 2) (3 / 5 - z)

variable {R : Mat} {u y z : ℝ}

private theorem scalar {p q r : ℝ} (a : |p + r| ≤ 1 / 2) (b : |p - r| ≤ 1 / 2)
    (c : |q + r| ≤ 1 / 2) (d : |q - r| ≤ 1 / 2) (h : 1 / 2 < |p + q| + |r|) :
    ∃ f : Bool, 0 < signOf f * p ∧ 0 < signOf f * q ∧ 1 / 2 < signOf f * (p + q) + |r| := by
  rw [abs_le] at a b c d
  rcases le_total 0 (p + q) with g | g
  · rw [abs_of_nonneg g] at h
    refine ⟨true, ?_⟩
    simp only [signOf, ↓reduceIte, one_mul]
    cases le_total 0 r with
    | inl t => rw [abs_of_nonneg t] at h ⊢; exact ⟨by linarith, by linarith, h⟩
    | inr t => rw [abs_of_nonpos t] at h ⊢; exact ⟨by linarith, by linarith, h⟩
  · rw [abs_of_nonpos g] at h
    refine ⟨false, ?_⟩
    simp only [signOf, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    cases le_total 0 r with
    | inl t => rw [abs_of_nonneg t] at h ⊢; exact ⟨by linarith, by linarith, h⟩
    | inr t => rw [abs_of_nonpos t] at h ⊢; exact ⟨by linarith, by linarith, h⟩

namespace Evidence
variable (h : Evidence R u y z)
include h

theorem signs :
    ∃ i f, 0 < signOf f * R 0 i ∧ 0 < signOf f * R 1 i ∧
      1 / 2 < signOf f * (R 0 i * u + R 1 i * y) + |R 2 i| * z := by
  obtain ⟨i, hi⟩ := h.face
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, t⟩ := h.centre
  have hu : 0 < u := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 ≤ z := by linarith
  have hh : |u| ≤ margin R 0 := (abs_of_pos hu).trans_le h.wall
  have hs := sq_within (x := z) (r := 97 / 500) (by linarith) (by linarith)
  have ht := sq_within (x := y) (r := 2 / 5) (by linarith) (by linarith)
  have a₁ := inside_disk_393 h.frame hh (v := 0) (w := z) (by linarith) i
  have a₂ := inside_disk_393 h.frame hh (v := 0) (w := -z) (by linarith) i
  have b₁ := inside_ball h.frame (u := 0) (v := y) (w := z) (by linarith) i
  have b₂ := inside_ball h.frame (u := 0) (v := y) (w := -z) (by linarith) i
  simp only [mul_zero, zero_add, add_zero, mul_neg, ← sub_eq_add_neg] at a₁ a₂ b₁ b₂
  have eq : |R 2 i * z| = |R 2 i| * z := by rw [abs_mul, abs_of_nonneg hz]
  rw [← eq] at hi
  obtain ⟨f, hf, hg, he⟩ := scalar a₁ a₂ b₁ b₂ hi
  rw [← mul_assoc] at hf hg
  rw [eq] at he
  exact ⟨i, f, pos_of_mul_pos_left hf hu.le, pos_of_mul_pos_left hg hy.le, he⟩

theorem data {r : Rotation} {e : Bool} (rows : Rows R r e) : r.Data e u y z := by
  have sur : Function.Surjective order := by
    intro i
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  have hz (i : Axis) : |R 2 (order i)| = r.z i := by
    rw [rows.z]
    obtain ⟨_, _, _, _, _, _, a, b, c⟩ := r.rows
    apply abs_of_nonneg
    fin_cases i
    · exact a.symm ▸ r.cs.left
    · exact b.symm ▸ mul_nonneg r.cs.right r.uw.left
    · exact c.symm ▸ mul_nonneg r.cs.right r.uw.right
  refine ⟨h.centre, ?_, ?_, ?_⟩
  · rw [← rows.x, ← rows.x, ← rows.x]
    have he : width R 0 = |R 0 (order 0)| + |R 0 (order 1)| + |R 0 (order 2)| :=
      sum_three (by decide) (by decide) (by decide)
    simpa only [margin, he] using h.wall
  · obtain ⟨i, f, a, b, c⟩ := h.signs
    obtain ⟨j, rfl⟩ := sur i
    rw [rows.x] at a
    rw [rows.y, ← mul_assoc] at b
    rw [rows.x, rows.y, hz] at c
    exact ⟨j, f, a, b, c⟩
  · obtain ⟨i, hi⟩ := h.shift
    obtain ⟨j, rfl⟩ := sur i
    rw [rows.x, rows.y, hz] at hi
    change 1 / 2 < |r.facet e j (u - 1 / 10) (y - 1 / 2)| + r.z j * (3 / 5 - z) at hi
    rcases le_total 0 (r.facet e j (u - 1 / 10) (y - 1 / 2)) with ht | ht
    · exact ⟨j, true, by simpa only [signOf, ↓reduceIte, one_mul, abs_of_nonneg ht] using hi⟩
    · exact ⟨j, false, by simpa only [signOf, Bool.false_eq_true, ↓reduceIte,
        neg_one_mul, abs_of_nonpos ht] using hi⟩

theorem normal_bound [Transverse.Cover] (ha : 0 < R 2 0) (hb : 0 < R 2 1) (hc : 0 ≤ R 2 2)
    (hx : 0 ≤ R 0 2) (hm : 0 ≤ R 2 0 * R 0 1 - R 2 1 * R 0 0)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (2 / 25)) (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    |R 1 2 * (u - p) - R 0 2 * (y - 1 / 2 - q)| ≤ (R 2 0 + R 2 1) / 2 - R 2 0 * R 2 1 := by
  obtain ⟨r, e, hs, rows⟩ := normal h.frame ha.le hb.le (by positivity) hc hx hm
  have a : R 0 2 = r.s * r.A := (rows.x 0).trans r.rows.1
  have b : R 1 2 = signOf e * (r.s * r.B) := by
    change R 1 (order 0) = _
    rw [rows.y, r.rows.2.2.2.1]
  obtain ⟨_, _, _, _, _, _, _, d, f⟩ := r.rows
  have m : R 2 0 = r.s * r.U := (rows.z 1).trans d
  have n : R 2 1 = r.s * r.W := (rows.z 2).trans f
  have hh := mul_le_mul_of_nonneg_left ((h.data rows).chord_bound hp hq) hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs] at hh
  rw [a, b, m, n]
  unfold Rotation.gap at hh
  rw [show signOf e * (r.s * r.B) * (u - p) - r.s * r.A * (y - 1 / 2 - q) =
    r.s * (signOf e * r.B * (u - p) - r.A * (y - 1 / 2 - q)) by ring]
  linarith only [hh]

end Evidence
end

end SquarePacking.CubePacking.Seventeen.Transverse
