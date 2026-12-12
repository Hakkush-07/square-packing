module

public import SquarePacking.CubePacking.CubicWaste.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The paired ends of the tilted strip

Their widths vary in opposite directions. We track the *sum* of the counts so
that the two slope contributions cancel exactly. The final small pieces use
ordinary grids, rounded independently along both transverse coordinates. -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

def Roof (X b s Z : ℝ) : Region := fun x y z =>
  0 ≤ x ∧ x ≤ X ∧ 0 ≤ y ∧ y ≤ b + s * x ∧ 0 ≤ z ∧ z ≤ Z

def EndBox (X b s a t : ℝ) : Region := fun x y z =>
  0 ≤ x ∧ x ≤ X ∧ 0 ≤ y ∧ y ≤ b + s * x ∧ 0 ≤ z ∧ z ≤ a + t * y

/-- The residual heights and widths have common integer part D. -/
def Ends (X D u s v t r : ℝ) : Prop :=
  ∃ a b : ℝ, Fill (EndBox X (D + u) s (D + v) t) a ∧
    Fill (EndBox X (D + u) s (D - v - t) (-t)) b ∧ r ≤ a + b

def sample (b s : ℝ) (i : ℕ) := b + s * ((i : ℝ) + 1 / 2) - |s| / 2

private def rowCounts (Y : ℕ) (a t : ℝ) :=
  ∑ j ∈ range Y, (sample a t j - 1)

private theorem endRow (Y : ℕ) (a t : ℝ) :
    Fill (EndBox 1 Y 0 a t) (rowCounts Y a t) := by
  apply slices cutY (fun j => (j : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  intro i hi
  let r := sample a t i
  by_cases hn : r ≤ 1
  · exact Fill.empty (sub_nonpos.mpr hn)
  have hpos : 0 ≤ r := by linarith
  have hg : Fill (Box 1 1 ⌊r⌋₊) (r - 1) := by
    have h : Fill (Box 1 1 ⌊r⌋₊) (⌊r⌋₊:ℝ) := by simpa using grid 1 1 ⌊r⌋₊
    exact h.mono (by linarith [Nat.lt_floor_add_one r])
  apply hg.shift 0 i 0
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  have hi' : (i : ℝ) + 1 ≤ Y := by exact_mod_cast hi
  have h0 : 0 ≤ (i : ℝ) := by positivity
  have hu := rounding (s := t) (x := y + i) (i := i) (by linarith) (by linarith)
  have hl := hz'.trans (Nat.floor_le hpos)
  unfold r sample at hl
  simp only [EndBox, add_zero, zero_mul, Nat.cast_add, Nat.cast_one]
  exact ⟨⟨hx, hx', by linarith, by linarith, hz, by linarith⟩, by linarith, by linarith⟩

private def gridCount (X : ℕ) (b s a t : ℝ) :=
  ∑ i ∈ range X, rowCounts ⌊sample b s i⌋₊ a t

private theorem gridEnd (X : ℕ) (b s a t : ℝ) :
    Fill (EndBox X b s a t) (gridCount X b s a t) := by
  apply slices cutX (fun j => (j : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  intro i hi
  let r := sample b s i
  by_cases hn : r ≤ 0
  · apply Fill.empty
    change rowCounts ⌊r⌋₊ a t ≤ 0
    simp [rowCounts, Nat.floor_eq_zero.mpr (by linarith : r < 1)]
  apply (endRow ⌊r⌋₊ a t).shift i 0 0
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  have hi' : (i : ℝ) + 1 ≤ X := by exact_mod_cast hi
  have h0 : 0 ≤ (i : ℝ) := by positivity
  have hu := rounding (s := s) (x := x + i) (i := i) (by linarith) (by linarith)
  have hl := Nat.floor_le (show 0 ≤ r by linarith)
  simp only [EndBox, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at *
  unfold r sample at hl hy'
  exact ⟨⟨by linarith, by linarith, hy, by linarith, hz, hz'⟩, by linarith, by linarith⟩

private theorem row_pair (D v : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (Y : ℕ) :
    (Y : ℝ) * (2 * D - 4) ≤ rowCounts Y (D + v) t + rowCounts Y (D - v - t) (-t) := by
  unfold rowCounts
  rw [← sum_add_distrib]
  have he : (Y : ℝ) * (2 * D - 4) = ∑ _i ∈ range Y, (2 * D - 4) := by simp; ring
  rw [he]
  apply sum_le_sum
  intro i _
  simp only [sample, abs_neg, abs_of_nonneg ht]
  linarith

theorem grid_ends (X : ℕ) {D u s v t : ℝ} (hD : 0 ≤ D)
    (hu : u ≤ D) (hu' : u + s * X ≤ D) (hs : |s| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Ends X D u s v t (2 * D * area X (D + u) s - 12 * X * D) := by
  refine ⟨_, _, gridEnd X _ _ _ _, gridEnd X _ _ _ _, ?_⟩
  unfold gridCount
  rw [← sum_add_distrib]
  have he : 2 * D * area X (D + u) s - 12 * X * D =
      ∑ i ∈ range X, (2 * D * (D + u + s * ((i : ℝ) + 1 / 2)) - 12 * D) := by
    rw [sum_sub_distrib, ← mul_sum, sum_mid]; simp; ring
  rw [he]
  apply sum_le_sum
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ X := by exact_mod_cast mem_range.mp hi
  have hn := Nat.cast_nonneg (α := ℝ) i
  let g := D + u + s * ((i : ℝ) + 1 / 2)
  let Y := ⌊sample (D + u) s i⌋₊
  apply le_trans _ (row_pair D v ht ht' Y)
  have hg : g ≤ 2 * D := by
    unfold g
    rcases le_total 0 s with h | h
    · linarith only [hu', mul_le_mul_of_nonneg_left
        (show (i : ℝ) + 1 / 2 ≤ X by linarith) h]
    · linarith only [hu, mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (i : ℝ) + 1 / 2 by linarith)]
  have hY : (Y : ℝ) ≤ 2 * D := by
    unfold Y
    rcases le_total 0 (sample (D + u) s i) with h | h
    · apply (Nat.floor_le h).trans; unfold sample; unfold g at hg; linarith [abs_nonneg s]
    · rw [Nat.floor_eq_zero.mpr (by linarith : sample (D + u) s i < 1), Nat.cast_zero]
      positivity
  have hlow : g ≤ (Y : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (sample (D + u) s i)
    change sample _ _ _ < (Y : ℝ) + 1 at h
    unfold sample at h; unfold g
    linarith
  change 2 * D * g - 12 * D ≤ _
  linarith only [hY, mul_le_mul_of_nonneg_left hlow hD]

end SquarePacking.HypercubePacking.CubicWaste
