module

public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith

/-! # Assembling a four-orientation board from end walls -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def angles (f : Frame) : Finset ℝ := {0, f.β, f.γ, Real.arctan f.σ}

theorem angles_card (f : Frame) : (angles f).card ≤ 4 := by
  unfold angles
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  simp

/-- Use the exact stack height (n + t) / D and put the resulting smaller
square in the requested board. No change to Frame.square is needed. -/
theorem rounded_square_for (f : Frame) (A : Finset ℝ) {j : ℕ} (card : A.card ≤ j)
    (zero : 0 ∈ A) (stack : f.β ∈ A) {B n : ℕ} {L h w₀ cost : ℝ}
    (split : L = B + h) (hw : 0 ≤ w₀) (wide : f.t * h + 2 * w₀ ≤ B)
    (lo : n + f.t ≤ h * f.D) (hi : h * f.D ≤ n + f.t + (f.D - 1))
    (walls : ∀ u ∈ Icc 0 h, ∀ w ∈ Icc w₀ (w₀ + 1),
      Fits (A : Set ℝ) (f.trapezoid w u) (f.area w u - cost)) :
    orientationWaste j L ≤ 2 * L * f.t + 4 * cost + 2 * L * f.t ^ 2 := by
  let u := (n + f.t) / f.D
  have dp := zero_lt_one.trans_le f.Dlo
  have tp := f.ht
  have up : 0 ≤ u := div_nonneg (by positivity) dp.le
  have height : u * f.D = n + f.t := div_mul_cancel₀ _ dp.ne'
  have uh : u ≤ h := (div_le_iff₀ dp).mpr lo
  have gap : h - u ≤ f.t ^ 2 := by
    have hD := mul_le_mul_of_nonneg_left f.Dlo (sub_nonneg.mpr uh)
    linarith only [hD, height, hi, f.Dhi]
  let side := (B : ℝ) + u
  have sp : 0 ≤ side := add_nonneg (Nat.cast_nonneg _) up
  have sl : side ≤ L := by rw [split]; exact add_le_add_right uh _
  have lp := sp.trans sl
  have su : L - side ≤ f.t ^ 2 := by simpa [side, split] using gap
  have wu : f.t * u + 2 * w₀ ≤ B :=
    (add_le_add_left (mul_le_mul_of_nonneg_left uh tp.le) _).trans wide
  have inner : Fits (A : Set ℝ) (box side side)
      (side ^ 2 - 2 * side * f.t - 4 * cost) :=
    f.square zero stack height rfl hw up wu (walls u ⟨up, uh⟩)
  apply restricted_of_fits lp A card
  apply inner.mono
  · rintro z ⟨a, b, c, d⟩
    exact ⟨a, b.trans_le sl, c, d.trans_le sl⟩
  · linarith only [mul_le_mul_of_nonneg_left su lp, sq_nonneg (L - side),
      mul_le_mul_of_nonneg_right sl tp.le]

theorem rounded_square (f : Frame) {B n : ℕ} {L h w₀ cost : ℝ}
    (split : L = B + h) (hw : 0 ≤ w₀) (wide : f.t * h + 2 * w₀ ≤ B)
    (lo : n + f.t ≤ h * f.D) (hi : h * f.D ≤ n + f.t + (f.D - 1))
    (walls : ∀ u ∈ Icc 0 h, ∀ w ∈ Icc w₀ (w₀ + 1),
      Fits (angles f : Set ℝ) (f.trapezoid w u) (f.area w u - cost)) :
    orientationWaste 4 L ≤ 2 * L * f.t + 4 * cost + 2 * L * f.t ^ 2 :=
  rounded_square_for f (angles f) (angles_card f) (by simp [angles]) (by simp [angles])
    split hw wide lo hi walls

end SquarePacking.WastedSpace.FourAngles
