module

public import SquarePacking.SquareCovering.Sharp.Multiplicity
import Mathlib.Tactic.Ring

/-! # Counting the completed family and identifying its excess -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- A bound for original tiles from replacement plus a separate area
bound for the exterior cells. Both count whole tiles. -/
def localCount (r : ℝ) : ℝ≥0∞ :=
  ↑((2 * ⌈r + 2⌉₊) ^ 2 : ℕ) + diskArea (r + 1 + 1)

@[simp] theorem localCount_ne_top (r : ℝ) : localCount r ≠ ⊤ := by
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, diskArea_ne_top _⟩

/-- One finite list includes every tile that can meet the disk. There is
no requirement that the disk be contained in the target. -/
theorem completed_count (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (p : Point) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))),
      (s.card : ℝ≥0∞) ≤ localCount r ∧
      (∀ i, i ∈ s ↔ (complete t L i).center ∈ disk p (r + 1)) ∧
      ∀ i x, x ∈ disk p r → x ∈ (complete t L i).closedTile → i ∈ s := by
  classical
  let a := Finset.univ.filter fun i => (t i).center ∈ disk p (r + 1)
  obtain ⟨b, size, hb, _⟩ := exists_finset_disk_cover
    (fun z : ExteriorQuadrant × (ℕ × ℕ) => z.1.cell L L z.2)
    (ExteriorQuadrant.disjoint_cells hl hl) p r
  have mem (i) : i ∈ a.disjSum b ↔ (complete t L i).center ∈ disk p (r + 1) := by
    cases i with
    | inl j => simp [a, complete]
    | inr z => exact Finset.inr_mem_disjSum.trans (hb z)
  refine ⟨a.disjSum b, ?_, mem, fun i x hx hi => (mem i).mpr ?_⟩
  · rw [Finset.card_disjSum, Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr (original_count c opt p hr a
      fun i hi => (Finset.mem_filter.mp hi).2)) size
  · exact mem_disk_comm.mp ((complete t L i).disk_subset_center_disk hi r (mem_disk_comm.mp hx))

/-- Away from the countably many grid edges, exterior tiles contribute
one off the board and zero on it. Overhang is therefore counted in full. -/
theorem completed_density (t : Fin n → UnitSquare) (hl : 0 ≤ L) :
    ∀ᵐ p ∂volume, (∑' i, (complete t L i).closedTile.indicator (1 : Point → ℝ) p) =
      1 + excessDensity t L p := by
  let u (z : ExteriorQuadrant × (ℕ × ℕ)) := z.1.cell L L z.2
  have regular : ∀ᵐ p ∂volume, ∀ z, p ∈ (u z).closedTile → p ∈ (u z).openTile := by
    refine ae_all_iff.mpr fun z => ?_
    filter_upwards [(u z).closedTile_ae_eq_openTile] with p hp
    exact hp.mp
  filter_upwards [regular] with p reg
  let g (i) : ℝ := (complete t L i).closedTile.indicator 1 p
  have outside : HasSum (g ∘ Sum.inr) (1 - (rect L L).indicator 1 p) := by
    by_cases hp : p ∈ rect L L
    · rw [indicator_of_mem hp, Pi.one_apply, sub_self]
      have zero : g ∘ Sum.inr = 0 := by
        ext z
        exact indicator_of_notMem (fun h =>
          disjoint_left.mp (z.1.openTile_disjoint_rect L L z.2) (reg z h) hp) _
      rw [zero]
      exact hasSum_zero
    · obtain ⟨z, hz⟩ := ExteriorQuadrant.exists_cell_outside hl hp
      have only : ∀ w ≠ z, (g ∘ Sum.inr) w = 0 := fun w h =>
        indicator_of_notMem (fun hw =>
          disjoint_left.mp (ExteriorQuadrant.disjoint_cells hl hl h) (reg w hw) (reg z hz)) _
      rw [indicator_of_notMem hp, sub_zero,
        show (1 : ℝ) = (g ∘ Sum.inr) z from (indicator_of_mem hz (1 : Point → ℝ)).symm]
      exact hasSum_single z only
  have total := HasSum.sum (f := g) (hasSum_fintype (g ∘ Sum.inl)) outside
  apply total.tsum_eq.trans
  change (∑ i, (t i).closedTile.indicator (1 : Point → ℝ) p) + _ = _
  unfold excessDensity
  ring

end SquarePacking.SquareCovering.Sharp
