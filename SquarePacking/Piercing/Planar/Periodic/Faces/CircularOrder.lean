module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Circle

/-! # Ordering the sites on an empty circle

Fix a site `x`. Every other site lies strictly on the inward side of
the tangent at `x`, so the sign of the turn orders the remaining sites.
This works even when more than three sites minimize the same distance.
-/

@[expose] public section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {c x y z w : Point 2}

/-- Twice the scalar product of the chord with the inward radius. -/
private def inward (c x y : Point 2) : ℝ :=
  2 * ((c 0 - x 0) * (y 0 - x 0) + (c 1 - x 1) * (y 1 - x 1))

private theorem chord_inward (hx : OnEmpty P c x) (hy : OnEmpty P c y) :
    distanceSq x y = inward c x y := by
  have eq := hx.eq hy
  unfold distanceSq inward at *
  linarith only [eq]

private theorem chord_identity (a b u v p q : ℝ)
    (ha : a ^ 2 + b ^ 2 = 2 * (p * a + q * b))
    (hu : u ^ 2 + v ^ 2 = 2 * (p * u + q * v)) :
    (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) * ((u - a) ^ 2 + (v - b) ^ 2) =
      4 * (p ^ 2 + q ^ 2) * (a * v - b * u) ^ 2 := by
  calc
    _ = ((a ^ 2 + b ^ 2) * u - (u ^ 2 + v ^ 2) * a) ^ 2 +
        ((a ^ 2 + b ^ 2) * v - (u ^ 2 + v ^ 2) * b) ^ 2 := by ring
    _ = _ := by rw [ha, hu]; ring

/-- The product of the three squared side lengths equals four times
the squared circumradius times the squared determinant. -/
theorem OnEmpty.chord_product (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) :
    distanceSq x y * distanceSq x z * distanceSq y z =
      4 * distanceSq x c * turn x y z ^ 2 := by
  have rev (u v : Point 2) :
      (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = distanceSq u v := by
    unfold distanceSq
    ring
  have eq := chord_identity (y 0 - x 0) (y 1 - x 1) (z 0 - x 0) (z 1 - x 1)
    (c 0 - x 0) (c 1 - x 1) (by rw [rev]; exact chord_inward hx hy)
    (by rw [rev]; exact chord_inward hx hz)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, rev, rev, rev, rev] at eq
  exact eq

theorem OnEmpty.turn_ne_zero (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    turn x y z ≠ 0 := by
  intro h
  have pos := mul_pos (mul_pos (distanceSq_pos hxy) (distanceSq_pos hxz)) (distanceSq_pos hyz)
  rw [hx.chord_product hy hz, h] at pos
  simp at pos

/-- The inward projection gives positive weights expressing the turn
of the outside pair in terms of the two successive turns. -/
private theorem turn_identity (c x y z w : Point 2) :
    turn x y w * inward c x z =
      turn x y z * inward c x w + turn x z w * inward c x y := by
  unfold turn inward
  ring

theorem OnEmpty.turn_trans (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (hw : OnEmpty P c w)
    (h : 0 < turn x y z) (k : 0 < turn x z w) : 0 < turn x y w := by
  have xy : x ≠ y := by rintro rfl; simp [turn] at h
  have xz : x ≠ z := by rintro rfl; simp [turn] at h
  have xw : x ≠ w := by rintro rfl; simp [turn] at k
  have eq := turn_identity c x y z w
  rw [← chord_inward hx hy, ← chord_inward hx hz, ← chord_inward hx hw] at eq
  apply pos_of_mul_pos_left _ (distanceSq_pos xz).le
  rw [eq]
  exact add_pos (mul_pos h (distanceSq_pos xw)) (mul_pos k (distanceSq_pos xy))

/-- Move the base point of the circular order from `x` to `z`. -/
theorem OnEmpty.turn_fourth (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (hw : OnEmpty P c w)
    (h : 0 < turn x y z) (k : 0 < turn x z w) : 0 < turn y z w := by
  rw [turn_cycle]
  exact hz.turn_trans hw hx hy (by rw [← turn_cycle]; exact k) (by rw [turn_cycle]; exact h)

end SquarePacking.Piercing.Planar
