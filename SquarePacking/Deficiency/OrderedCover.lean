module

public import SquarePacking.Deficiency.OrderedCover.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered covering along a shortened axis

At waste at most c k^(3/8), every fixed exceptional fraction gives
uniform loss O(B k^(-1/96) + K k^(-5/8)). The two constants B and K
bound a periodic test and its Lipschitz constant. The cut is an integer
chosen on the physical line before the test is specified. Shortening
the width suffices for rows. A smaller square also gives columns by
a quarter turn. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open StripCover WastedSpace.SharpWaste.Spans

/-- One cut on each retained row works for all cutoffs and tests.
The packing may use the full height of the board. -/
theorem on_rows {c ε : ℝ} (pc : 0 < c) (pε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      P.StrictlyCompressed → P.waste ≤ c * (k : ℝ) ^ (3 / 8 : ℝ) →
        Covers (rowTest P) k ε (loss D k) := by
  obtain ⟨D, pd, blocks⟩ := on_blocks pc pε
  refine ⟨D, pd, ?_⟩
  filter_upwards [blocks, height_large] with k good large
  intro n P width hw
  rw [← allowance_eq] at hw
  exact (good P width hw).covers large

/-- Horizontal part of (O1), uniformly over all positive shortenings
of the width and all packings with the stated waste bound. -/
theorem typical_rows {c ε τ : ℝ} (pc : 0 < c) (pε : 0 < ε) (pt : 0 < τ) (B K : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k), P.StrictlyCompressed →
      let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
      P.waste ≤ E → Passages (rowTest P) k E ε τ B K := by
  obtain ⟨D, _, rows⟩ := on_rows pc pε
  filter_upwards [rows, cutoffs pc, loss_small D B K pt] with k good cuts small
  intro n P width E hw
  rw [allowance_eq] at cuts
  exact (good P width hw).passages cuts small

/-- A single constant works on both axes and for all admissible cutoffs
and tests. See `Split` for their order and `loss_eq` for the powers of k. -/
theorem both_axes {c ε : ℝ} (pc : 0 < c) (pε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k) {a : ℝ},
      0 < a → a < k → (∀ i, (P.tile i).closedTile ⊆ rect a a) →
      P.waste ≤ c * (k : ℝ) ^ (3 / 8 : ℝ) →
        Covers (rowTest P) k ε (loss D k) ∧ Covers (columnTest P) k ε (loss D k) := by
  obtain ⟨D, pd, rows⟩ := on_rows pc pε
  refine ⟨D, pd, ?_⟩
  filter_upwards [rows] with k good
  intro n P a pa ak inside hw
  obtain ⟨left, down⟩ := compressions P pa ak inside
  exact ⟨good P left hw, columns P (good (Quarter.packing P) down hw)⟩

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
