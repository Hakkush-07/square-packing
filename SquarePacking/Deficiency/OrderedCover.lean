module

public import SquarePacking.Deficiency.OrderedCover.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered covering on both axes of a strictly compressed square

At waste at most c k^(3/8), every fixed exceptional fraction gives
uniform loss O(B k^(-1/96) + K k^(-5/8)). The two constants B and K
bound a periodic test and its Lipschitz constant. The cut is an integer
chosen on the physical line before the test is specified. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open StripCover WastedSpace.SharpWaste.Spans

/-- A single constant works on both axes and for all admissible cutoffs
and tests. See `Split` for their order and `loss_eq` for the powers of k. -/
theorem both_axes {c ε : ℝ} (pc : 0 < c) (pε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k) {a : ℝ},
      0 < a → a < k → (∀ i, (P.tile i).closedTile ⊆ rect a a) →
      P.waste ≤ c * (k : ℝ) ^ (3 / 8 : ℝ) →
        Covers (rowTest P) k ε (loss D k) ∧ Covers (columnTest P) k ε (loss D k) := by
  obtain ⟨D, pd, blocks⟩ := on_blocks pc pε
  refine ⟨D, pd, ?_⟩
  filter_upwards [blocks, height_large] with k good large
  intro n P a pa ak inside hw
  rw [← allowance_eq] at hw
  obtain ⟨left, down⟩ := compressions P pa ak inside
  exact ⟨(good P left hw).covers large,
    columns P ((good (Quarter.packing P) down hw).covers large)⟩

/-- Ordered covering (O1). For any fixed test bounds B, K and tolerance τ,
the fraction of exceptional lines on each axis tends to zero, uniformly
over all the indicated packings. -/
theorem typical_lines {c ε τ : ℝ} (pc : 0 < c) (pε : 0 < ε) (pt : 0 < τ) (B K : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k) {a : ℝ},
      0 < a → a < k → (∀ i, (P.tile i).closedTile ⊆ rect a a) →
      let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
      P.waste ≤ E → Passages (rowTest P) k E ε τ B K ∧ Passages (columnTest P) k E ε τ B K := by
  obtain ⟨D, _, axes⟩ := both_axes pc pε
  filter_upwards [axes, cutoffs pc, loss_small D B K pt] with k both cuts small
  intro n P a pa ak inside E hw
  obtain ⟨rows, cols⟩ := both P pa ak inside hw
  rw [allowance_eq] at cuts
  exact ⟨rows.passages cuts small, cols.passages cuts small⟩

end SquarePacking.Deficiency.OrderedCover
