module

public import SquarePacking.CubePacking.SideThree.Transverse.Exclude

/-! # Cases for the facet missed by the face centre -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
namespace Rotation

variable (r : Rotation)

theorem rows :
    r.x 0 = r.s * r.A ∧ r.x 1 = -(r.A * r.c * r.U) - r.B * r.W ∧
    r.x 2 = -(r.A * r.c * r.W) + r.B * r.U ∧
    r.y 0 = r.s * r.B ∧ r.y 1 = -(r.B * r.c * r.U) + r.A * r.W ∧
    r.y 2 = -(r.B * r.c * r.W) - r.A * r.U ∧
    r.z 0 = r.c ∧ r.z 1 = r.s * r.U ∧ r.z 2 = r.s * r.W := by
  norm_num [x, y, z, X, Y, Z, pick, bit, first, second, third, unit]

/-- Necessary inequalities from the two misses, before the chord test. -/
structure Data (e : Bool) (u y z : ℝ) : Prop where
  centre : Centre (500 * u) (500 * y) (500 * z)
  wall : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2
  face : ∃ i f, 0 < signOf f * r.x i ∧ 0 < signOf f * signOf e * r.y i ∧
    1 / 2 < signOf f * r.facet e i u y + r.z i * z
  shift : ∃ i f, 1 / 2 < signOf f * r.facet e i (u - 1 / 10) (y - 1 / 2) + r.z i * (3 / 5 - z)

variable {r} {u y z : ℝ}

private theorem shift_cases [Transverse.Cover] (i : Axis) (b : Bool) :
    ∃ t : Tree, t.check ⟨true, true, true, 0, true, i, b, true⟩ root := by
  fin_cases i <;> cases b
  · exact Cover.checked 7
  · exact Cover.checked 6
  · exact Cover.checked 9
  · exact Cover.checked 8
  · exact Cover.checked 11
  · exact Cover.checked 10

private theorem false_cases [Transverse.Cover] (b : Bool) :
    (∃ t : Tree, t.check ⟨false, b, !b, 1, false, 0, false, false⟩ root) ∧
    (∃ t : Tree, t.check ⟨false, b, !b, 2, true, 0, false, false⟩ root) := by
  cases b
  · exact ⟨Cover.checked 2, Cover.checked 3⟩
  · exact ⟨Cover.checked 4, Cover.checked 5⟩

private theorem face_sign {e : Bool} {i : Axis} {f : Bool}
    (h : 0 < signOf f * r.x i) (g : 0 < signOf f * signOf e * r.y i) :
    (i = 0 ∧ e = true ∧ f = true) ∨ (i = 1 ∧ f = false) ∨ (i = 2 ∧ f = !e) := by
  obtain ⟨a, b, _, c, _, d, _⟩ := r.rows
  have h₀ : 0 ≤ r.x 0 := a.symm ▸ mul_nonneg r.cs.right r.ab.left
  have g₀ : 0 ≤ r.y 0 := c.symm ▸ mul_nonneg r.cs.right r.ab.right
  have h₁ : r.x 1 ≤ 0 := by
    rw [b]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg r.ab.left r.cs.left) r.uw.left)) (mul_nonneg r.ab.right r.uw.right))
  have g₂ : r.y 2 ≤ 0 := by
    rw [d]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg r.ab.right r.cs.left) r.uw.right)) (mul_nonneg r.ab.left r.uw.left))
  fin_cases i <;> cases e <;> cases f <;> norm_num [signOf] at h g ⊢ <;> linarith

theorem Data.same [Transverse.Cover] (h : Data r true u y z) :
    r.B * u + r.A * (29 / 50 - y) ≤ r.gap := by
  by_contra! hc
  obtain ⟨i, f, a, b, miss⟩ := h.face
  rcases face_sign a b with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨k, g, hs⟩ := h.shift
    exact r.exclude h.centre h.wall (shift_cases k g)
      (by simpa [chord, bit, sub_pos] using hc)
      (sub_pos.mpr miss) (fun _ => sub_pos.mpr hs)
  · have tree : ∃ t : Tree, t.check ⟨true, true, true, 1, false, 0, false, false⟩ root :=
      Cover.checked 0
    exact r.exclude h.centre h.wall tree (by simpa [chord, bit, sub_pos] using hc)
      (sub_pos.mpr miss) (by simp)
  · have tree : ∃ t : Tree, t.check ⟨true, true, true, 2, false, 0, false, false⟩ root :=
      Cover.checked 1
    exact r.exclude h.centre h.wall tree (by simpa [chord, bit, sub_pos] using hc)
      (sub_pos.mpr miss) (by simp)

theorem Data.opposite [Transverse.Cover] (h : Data r false u y z) :
    r.B * u ≤ r.gap ∧ r.A * (29 / 50 - y) ≤ r.gap := by
  have test (b : Bool) :
      bit b * r.B * u + bit (!b) * r.A * (29 / 50 - y) ≤ r.gap := by
    by_contra! hc
    obtain ⟨i, f, a, e, miss⟩ := h.face
    rcases face_sign a e with ⟨_, he, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases he
    · exact r.exclude h.centre h.wall (false_cases b).1 (sub_pos.mpr hc)
        (sub_pos.mpr miss) (by simp)
    · exact r.exclude h.centre h.wall (false_cases b).2 (sub_pos.mpr hc)
        (sub_pos.mpr miss) (by simp)
  exact ⟨by simpa [bit] using test true, by simpa [bit] using test false⟩

theorem Data.chord_bound [Transverse.Cover] {e : Bool} (h : Data r e u y z)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (2 / 25)) (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    |signOf e * r.B * (u - p) - r.A * (y - 1 / 2 - q)| ≤ r.gap := by
  have hu : 0 ≤ u - p := by linarith only [h.centre.first.1, hp.2]
  have hy : y - 1 / 2 - q ≤ 0 := by linarith only [h.centre.second.2, hq.1]
  have a := mul_nonneg r.ab.right hu
  have b := mul_nonpos_of_nonneg_of_nonpos r.ab.left hy
  have c := mul_nonneg r.ab.right hp.1
  have d := mul_le_mul_of_nonneg_left hq.2 r.ab.left
  rw [abs_le]
  cases e
  · obtain ⟨t, s⟩ := h.opposite
    simp only [signOf, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith only [a, b, c, d, t, s]
  · have t := h.same
    simp only [signOf, ↓reduceIte]
    constructor <;> linarith only [a, b, c, d, t]

end Rotation
end

end SquarePacking.CubePacking.Seventeen.Transverse
