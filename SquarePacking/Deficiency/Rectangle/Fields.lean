module

public import SquarePacking.Deficiency.Rectangle.Extension
public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith

/-! # Fields on the original rectangle and on its square extension

Any component with zero weight at inclination zero sees precisely the
original tilted tiles, including when the kernel crosses a wall.
-/

public section

open Set MeasureTheory
open SquarePacking.WastedSpace.SharpWaste

namespace SquarePacking.Deficiency.Rectangle

variable {m n k r : ℕ} {δ : ℝ}

private theorem raw_field {a b : ℝ} (P : Packing (Fin m) a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : UnitSquare → ℝ) (zero : ∀ q, q.inclination = 0 → f q = 0) :
    tileField P.pinwheelCompletion (f ∘ P.pinwheelCompletion) = P.weightDensity (f ∘ P.tile) := by
  have hd := P.pinwheelCompletion_disjoint ha hb
  funext p
  by_cases hit : ∃ i, p ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := hit
    rw [tileField_of_mem _ hd _ (i := Sum.inl i) hi, P.weightDensity_of_mem _ hi]
    rfl
  rw [P.weightDensity_of_outside _ (not_exists.mp hit)]
  by_cases covered : ∃ i, p ∈ (P.pinwheelCompletion i).openTile
  · obtain ⟨i, hi⟩ := covered
    rw [tileField_of_mem _ hd _ hi]
    cases i with
    | inl i => exact (hit ⟨i, hi⟩).elim
    | inr j => exact zero _ (gridSquare_inclination (j.1.gridIndex j.2))
  exact tileField_of_outside _ _ (not_exists.mp covered)

private theorem cap_zero (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare)
    (hz : q.inclination = 0) : capVector δ q = 0 :=
  norm_eq_zero.mp (by rw [norm_capVector hp hs, hz, min_eq_left hp.le])

private theorem slope_zero (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare)
    (hz : q.inclination = 0) : slopeWeight δ q = 0 := by
  simpa only [hz, min_eq_left hp.le, mul_zero, abs_nonpos_iff] using slopeWeight_le_cap hp hs q

theorem SquareExtension.component {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n}
    (ext : SquareExtension P Q) (f : UnitSquare → ℝ) (zero : ∀ q, q.inclination = 0 → f q = 0) :
    smoothComponent Q.pinwheelCompletion f = smoothComponent P.pinwheelCompletion f := by
  unfold smoothComponent
  rw [raw_field Q (Nat.cast_nonneg _) (Nat.cast_nonneg _) f zero,
      raw_field P (Nat.cast_nonneg _) (Nat.cast_nonneg _) f zero, ext.density f zero]

theorem SquareExtension.fields {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n}
    (ext : SquareExtension P Q) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
    capField Q.pinwheelCompletion δ = capField P.pinwheelCompletion δ ∧
      capVelocity Q.pinwheelCompletion δ = capVelocity P.pinwheelCompletion δ := by
  refine ⟨?_, ext.component _ (slope_zero hp hs)⟩
  funext z
  apply Complex.ext
  · exact congrFun (ext.component (signedCap δ)
      (fun q h => congrArg Complex.re (cap_zero hp hs q h))) z
  exact congrFun (ext.component (crossCap δ)
    (fun q h => congrArg Complex.im (cap_zero hp hs q h))) z

/-- The relevant outer endpoint is at the height of the original rectangle. -/
theorem outside_fields {a b : ℝ} (P : Packing (Fin m) a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {y : ℝ} (out : y ≤ -1 ∨ b + 1 ≤ y) (x : ℝ) :
    capField P.pinwheelCompletion δ (x, y) = 0 ∧ capVelocity P.pinwheelCompletion δ (x, y) = 0 := by
  have vanish (f : UnitSquare → ℝ) (zero : ∀ q, q.inclination = 0 → f q = 0) :
      smoothComponent P.pinwheelCompletion f (x, y) = 0 := by
    unfold smoothComponent
    rw [raw_field P ha hb f zero]
    change (∫ z, P.weightDensity (f ∘ P.tile) z * angleKernel ((x, y) - z)) = 0
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro z
    by_cases h : angleKernel ((x, y) - z) = 0
    · exact mul_eq_zero_of_right _ h
    apply mul_eq_zero_of_left
    apply P.weightDensity_of_outside
    intro i hi
    have near : |y - z.2| ≤ 1 / 200 := (Charging.kernel_small h .vertical).2
    have hy := (P.openTile_subset i hi).2
    rcases out with a | a <;> linarith [(abs_le.mp near).1, (abs_le.mp near).2, hy.1, hy.2]
  refine ⟨?_, vanish _ (slope_zero hp hs)⟩
  apply Complex.ext
  · exact vanish (signedCap δ) (fun q h => congrArg Complex.re (cap_zero hp hs q h))
  exact vanish (crossCap δ) (fun q h => congrArg Complex.im (cap_zero hp hs q h))

end SquarePacking.Deficiency.Rectangle
