module

public import SquarePacking.Piercing.Planar.Charge.Edge
import Mathlib.Tactic.FieldSimp

/-! # Triangle area and signed circumcentre heights from the three lengths -/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

/-- Heron's formula with the factors expanded in the two sides a,b. -/
def Heron (a b c A : ℝ) : Prop :=
  16 * A ^ 2 = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2

/-- Signed height measured from the side of length t towards the opposite
vertex. Its value is half the base times the cotangent of the opposite angle. -/
def sideHeight (t a b A : ℝ) := t * (a ^ 2 + b ^ 2 - t ^ 2) / (8 * A)

/-- Sum of charges over the three incidences of a triangle. -/
def triangleCharge (a b c A : ℝ) :=
  charge a (sideHeight a b c A) + charge b (sideHeight b a c A) + charge c (sideHeight c a b A)

variable {a b c t A : ℝ}

theorem Heron.swap (h : Heron a b c A) : Heron b a c A := by
  unfold Heron at *
  linarith only [h]

theorem Heron.rotate (h : Heron a b c A) : Heron b c a A := by
  unfold Heron at *
  linarith only [h]

theorem Heron.swap_last (h : Heron a b c A) : Heron a c b A := h.swap.rotate

theorem Heron.area_le (h : Heron a b c A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * A ≤ a * b := by
  unfold Heron at h
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  linarith only [h, sq_nonneg (a ^ 2 + b ^ 2 - c ^ 2)]

/-- At fixed area and base, equality occurs when the other two sides agree. -/
theorem sideHeight_lower_bound (ht : 0 < t) (hA : 0 < A) (h : Heron a b t A) :
    A / t - t ^ 3 / (16 * A) ≤ sideHeight t a b A := by
  unfold sideHeight
  unfold Heron at h
  field_simp
  linarith only [h, sq_nonneg (a ^ 2 - b ^ 2)]

end SquarePacking.Piercing.Planar
