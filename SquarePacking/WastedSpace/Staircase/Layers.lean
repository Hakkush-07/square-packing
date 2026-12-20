module

public import SquarePacking.WastedSpace.Staircase.Regions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two triangular families in a staircase layer

Reindex an r by n rectangle. The first n − i indices of row i stay in the row.
Each remaining index goes to a column, ordered from right to left.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- Admissible indices for the rows of lengths n, n−1, …, n−r+1. -/
def Row (r n i j : ℕ) : Prop := i < r ∧ i + j < n

/-- Admissible indices for the complementary columns of lengths r−1, …, 1. -/
def Col (r i j : ℕ) : Prop := i + j + 1 < r

theorem Fits.layer {A : Set ℝ} {U : Set Point} (r n : ℕ)
    (f g : ℕ → ℕ → UnitSquare) (af : ∀ i j, (f i j).angle ∈ A)
    (ag : ∀ i j, (g i j).angle ∈ A)
    (hf : ∀ i j, Row r n i j → (f i j).openTile ⊆ U)
    (hg : ∀ i j, Col r i j → (g i j).openTile ⊆ U)
    (ff : ∀ i j k l, Row r n i j → Row r n k l → ∀ z,
      z ∈ (f i j).openTile → z ∈ (f k l).openTile → i = k ∧ j = l)
    (gg : ∀ i j k l, Col r i j → Col r k l → ∀ z,
      z ∈ (g i j).openTile → z ∈ (g k l).openTile → i = k ∧ j = l)
    (fg : ∀ i j k l, Row r n i j → Col r k l → ∀ z,
      z ∈ (f i j).openTile → z ∈ (g k l).openTile → False) :
    Fits A U (r * (n : ℝ)) := by
  let tile (a : Fin r × Fin n) :=
    if a.1.val + a.2.val < n then f a.1.val a.2.val
    else g (n - 1 - a.2.val) (a.1.val + a.2.val - n)
  apply Fits.of_family tile (by simp)
  · intro a
    unfold tile
    split <;> first | apply af | apply ag
  · intro a
    unfold tile
    split
    · apply hf; unfold Row; omega
    · apply hg; unfold Col; omega
  · rintro ⟨i,j⟩ ⟨k,l⟩ z hi hk
    simp only [tile] at hi hk
    split at hi <;> split at hk
    · obtain ⟨a,b⟩ := ff _ _ _ _ (by exact ⟨i.isLt, by assumption⟩)
        (by exact ⟨k.isLt, by assumption⟩) z hi hk
      exact Prod.ext (Fin.ext a) (Fin.ext b)
    · exact (fg _ _ _ _ ⟨i.isLt, by assumption⟩ (by unfold Col; omega) z hi hk).elim
    · exact (fg _ _ _ _ ⟨k.isLt, by assumption⟩ (by unfold Col; omega) z hk hi).elim
    · obtain ⟨a,b⟩ := gg _ _ _ _ (by unfold Col; omega) (by unfold Col; omega) z hi hk
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem Row.bounds {r n i j : ℕ} (h : Row r n i j) :
    (i : ℝ) + 1 ≤ r ∧ (i : ℝ) + j + 1 ≤ n := by
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem Col.bound {r i j : ℕ} (h : Col r i j) : (i : ℝ) + j + 1 + 1 ≤ r := by
  unfold Col at h
  exact_mod_cast h

end SquarePacking.WastedSpace.Staircase
