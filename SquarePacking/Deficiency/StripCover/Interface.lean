module

public import SquarePacking.Deficiency.StripCover.Stack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching the facing tiles at an interface

At a nonzero offset both overlaps must survive the trimming. At zero
offset there is only a single overlap of length one.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered Window

variable {N : ℕ} {L R : Stack} {X m ε : ℝ}

structure Interface (L R : Stack) (N : ℕ) (X m ε : ℝ) : Prop where
  small : m ≤ 1 / 4
  pos : 0 < ε
  width : let p := Int.fract (L.phase - R.phase)
          6 * ε ≤ 1 - p ∧ (p = 0 ∨ 6 * ε ≤ p)
  disjoint : ∀ i ≤ N, ∀ j ≤ N, Disjoint (L.tile i).openTile (R.tile j).openTile
  heights : ∃ Y : ℝ, (∀ i ≤ N, Facing (L.tile i) 1 X (Y + center L.phase i) m ε) ∧
    ∀ j ≤ N, Facing (R.tile j) (-1) X (Y + center R.phase j) m ε

namespace Interface

variable (J : Interface L R N X m ε)

include J

theorem clearance (z : ℝ) : |saw z L.phase - saw z R.phase| + 6 * ε ≤ 1 := by
  let p := Int.fract (L.phase - R.phase)
  obtain ⟨s, h⟩ : 6 * ε ≤ 1 - p ∧ (p = 0 ∨ 6 * ε ≤ p) := J.width
  have eq := Int.fract_add_eq_or (L.phase - R.phase) (R.phase - z)
  rw [show L.phase - R.phase + (R.phase - z) = L.phase - z by ring] at eq
  change Int.fract (L.phase - z) = p + _ ∨ Int.fract (L.phase - z) = p + _ - 1 at eq
  have lo : 0 ≤ p := Int.fract_nonneg _
  have up : p < 1 := Int.fract_lt_one _
  rw [← le_sub_iff_add_le, abs_le]
  unfold saw
  rcases eq with a | a
  · constructor <;> linarith
  rcases h with zero | b
  · linarith [Int.fract_lt_one (R.phase - z), Int.fract_nonneg (L.phase - z)]
  constructor <;> linarith

theorem order (z : ℝ) {j : ℕ} (hj : j ∈ Finset.range N) :
    L.position X 1 z j ≤ R.position X (-1) z j +
      4 * ε * (|slope (L.atCut z j)| + |slope (R.atCut z j)|) := by
  obtain ⟨Y, hl, hr⟩ := J.heights
  have li := L.index_le hj z
  have ri := R.index_le hj z
  have A := hl _ li
  have B := hr _ ri
  rw [center_index L.reduced] at A
  rw [center_index R.reduced] at B
  have w : |Y + (label z j + saw z L.phase) - (Y + (label z j + saw z R.phase))| +
      6 * ε ≤ 1 := by rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact J.clearance z
  have b (φ) : |Y + label z j - (Y + (label z j + saw z φ))| ≤ 1 / 2 := by
    rw [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg]
    exact saw_abs z φ
  have f := face_order A B J.small J.pos (J.disjoint _ li _ ri) w (b _) (b _)
  unfold Stack.position Stack.atCut
  linarith only [f]

end Interface

end SquarePacking.Deficiency.StripCover
