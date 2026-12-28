module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Slabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Move the working ends out to slab edges

Neither endpoint can cut through a slab after moving it by
at most a quarter. A slab tangent from the outside contributes
no part of its interior.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {S : Finset ℝ} {T : Set ℝ} {B l r : ℝ}

theorem Slabs.edges (D : Slabs T B S) {c : ℝ} (hc : c ∈ S) :
    outside S (c - 1 / 8) ∧ outside S (c + 1 / 8) := by
  constructor <;> intro d hd
  all_goals
    rcases eq_or_ne c d with rfl | ne
    · rw [le_abs]; first | left; linarith | right; linarith
    rcases le_abs.mp (D.separated _ hc _ hd ne) with h | h
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))

theorem Slabs.adjust (D : Slabs T B S) (l r : ℝ) :
    ∃ a ∈ Icc (l - 1 / 4) l, ∃ b ∈ Icc r (r + 1 / 4), outside S a ∧ outside S b ∧
      ∀ c ∈ S, c + 1 / 8 ≤ a ∨ b ≤ c - 1 / 8 ∨ slab c ⊆ Icc a b := by
  have left : ∃ a ∈ Icc (l - 1 / 4) l, outside S a := by
    by_cases h : outside S l
    · exact ⟨l, ⟨by linarith, le_rfl⟩, h⟩
    unfold outside at h
    push Not at h
    obtain ⟨c, hc, close⟩ := h
    exact ⟨c - 1 / 8, ⟨by linarith [abs_lt.mp close], by linarith [abs_lt.mp close]⟩,
      (D.edges hc).1⟩
  have right : ∃ b ∈ Icc r (r + 1 / 4), outside S b := by
    by_cases h : outside S r
    · exact ⟨r, ⟨le_rfl, by linarith⟩, h⟩
    unfold outside at h
    push Not at h
    obtain ⟨c, hc, close⟩ := h
    exact ⟨c + 1 / 8, ⟨by linarith [abs_lt.mp close], by linarith [abs_lt.mp close]⟩,
      (D.edges hc).2⟩
  obtain ⟨a, ha, oa⟩ := left
  obtain ⟨b, hb, ob⟩ := right
  refine ⟨a, ha, b, hb, oa, ob, ?_⟩
  intro c hc
  rcases le_abs.mp (oa c hc) with h | h
  · exact Or.inl (by linarith)
  right
  rcases le_abs.mp (ob c hc) with k | k
  · exact Or.inr (Icc_subset_Icc (by linarith) (by linarith))
  exact Or.inl (by linarith)

end SquarePacking.WastedSpace.SharpWaste.Charging
