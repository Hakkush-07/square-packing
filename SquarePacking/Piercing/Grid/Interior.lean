module

public import SquarePacking.CubePacking.Geometry.Sections

/-! # Interior rounding for the cubic piercing grid

The nearest grid point and its three axial neighbours cannot all miss.
Each pair is at distance at most one, and each joining segment meets the
inscribed ball. Four misses would require four different intrinsic axes.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Grid

variable {R : Mat} {x y z u v w : ℝ}

private theorem missed (h : ¬ Inside R x y z) :
    ∃ i, 1 / 2 < |slab R x y z i| := by simpa [Inside, slab] using h

private theorem gap (hr : IsFrame R) (i : Axis)
    (hd : (x - u) ^ 2 + (y - v) ^ 2 + (z - w) ^ 2 ≤ 1) :
    |slab R x y z i - slab R u v w i| ≤ 1 := by
  have h := inside_ball hr (u := (x - u) / 2) (v := (y - v) / 2) (w := (z - w) / 2)
    (by linarith only [hd]) i
  unfold slab
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

private theorem distinct_at_midpoint (hr : IsFrame R) {i j : Axis}
    (hi : 1 / 2 < |slab R x y z i|) (hj : 1 / 2 < |slab R u v w j|)
    (hd : (x - u) ^ 2 + (y - v) ^ 2 + (z - w) ^ 2 ≤ 1)
    (hm : ((x + u) / 2) ^ 2 + ((y + v) / 2) ^ 2 + ((z + w) / 2) ^ 2 ≤ 1 / 4) :
    i ≠ j := by
  rintro rfl
  apply distinct_of_between hi hj (gap hr i hd) (inside_ball hr hm i)
    zero_le_one zero_le_one (by norm_num)
  unfold slab
  ring

private theorem small {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ halfDiagonal / 2) :
    a ^ 2 ≤ 1 / 8 ∧ 2 * a ^ 2 ≤ halfDiagonal * a := by
  constructor
  · linarith only [pow_le_pow_left₀ ha ha' 2, half_sq]
  · linarith only [mul_le_mul_of_nonneg_right ha' ha]

/-- In a reflected grid cell, one of the four nearest axial candidates
belongs to the closed tile, including at the critical grid spacing. -/
theorem interior_rounding (hr : IsFrame R)
    (hx : 0 ≤ x) (hxh : x ≤ halfDiagonal / 2) (hy : 0 ≤ y) (hyh : y ≤ halfDiagonal / 2)
    (hz : 0 ≤ z) (hzh : z ≤ halfDiagonal / 2) :
    Inside R x y z ∨ Inside R (x - halfDiagonal) y z ∨
      Inside R x (y - halfDiagonal) z ∨ Inside R x y (z - halfDiagonal) := by
  by_contra! h
  obtain ⟨i, hi⟩ := missed h.1
  obtain ⟨j, hj⟩ := missed h.2.1
  obtain ⟨k, hk⟩ := missed h.2.2.1
  obtain ⟨l, hl⟩ := missed h.2.2.2
  obtain ⟨x₁, x₂⟩ := small hx hxh
  obtain ⟨y₁, y₂⟩ := small hy hyh
  obtain ⟨z₁, z₂⟩ := small hz hzh
  -- The three axial segments meet the ball where the varying coordinate vanishes.
  have hij : i ≠ j := by
    rintro rfl
    apply distinct_of_between hi hj (gap hr i (by linarith only [half_sq]))
      (inside_ball hr (u := 0) (v := y) (w := z) (by linarith only [y₁, z₁]) i)
      (show 0 ≤ halfDiagonal - x by linarith only [hxh, half_pos]) hx
      (by linarith only [half_pos])
    unfold slab
    ring
  have hik : i ≠ k := by
    rintro rfl
    apply distinct_of_between hi hk (gap hr i (by linarith only [half_sq]))
      (inside_ball hr (u := x) (v := 0) (w := z) (by linarith only [x₁, z₁]) i)
      (show 0 ≤ halfDiagonal - y by linarith only [hyh, half_pos]) hy
      (by linarith only [half_pos])
    unfold slab
    ring
  have hil : i ≠ l := by
    rintro rfl
    apply distinct_of_between hi hl (gap hr i (by linarith only [half_sq]))
      (inside_ball hr (u := x) (v := y) (w := 0) (by linarith only [x₁, y₁]) i)
      (show 0 ≤ halfDiagonal - z by linarith only [hzh, half_pos]) hz
      (by linarith only [half_pos])
    unfold slab
    ring
  -- A missed nearest point puts all three other midpoints inside the ball.
  have far : 1 / 4 < x ^ 2 + y ^ 2 + z ^ 2 :=
    lt_of_not_ge fun hd => h.1 (inside_ball hr hd)
  have hjk := distinct_at_midpoint hr hj hk (by linarith only [half_sq])
    (by linarith only [half_sq, far, x₂, y₂, z₁])
  have hjl := distinct_at_midpoint hr hj hl (by linarith only [half_sq])
    (by linarith only [half_sq, far, x₂, z₂, y₁])
  have hkl := distinct_at_midpoint hr hk hl (by linarith only [half_sq])
    (by linarith only [half_sq, far, y₂, z₂, x₁])
  have four : ∀ a b c d : Axis, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False :=
    by decide +kernel
  exact four i j k l hij hik hil hjk hjl hkl

end SquarePacking.Piercing.Grid
