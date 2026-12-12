module

public import SquarePacking.Piercing.Density
public import SquarePacking.Piercing.Planar.Lattice.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The triangular lattice gives planar piercing density at most 2 / √3

The lattice shifts horizontally by half a unit from one row to the next.
A rectangular fundamental domain still works. First reduce the vertical
coordinate to choose the row, then reduce horizontally in that row.
-/

public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Piercing.Planar

open HypercubePacking

private def shifts : (Fin 2 → ℤ) →+ Point 2 where
  toFun z := triangularPoint (z 0) (z 1)
  map_zero' := by ext i; fin_cases i <;> simp [triangularPoint]
  map_add' z w := by
    ext i
    fin_cases i <;> simp [triangularPoint] <;> ring

private def cell : Set (Point 2) := Set.univ.pi fun i => Ico 0 (![1, rowSpacing] i)

private def index (x : Point 2) : Fin 2 → ℤ :=
  let n := ⌊x 1 / rowSpacing⌋
  ![⌊x 0 - (n : ℝ) / 2⌋, n]

private theorem mem_cell (x : Point 2) (z : Fin 2 → ℤ) :
    x - shifts z ∈ cell ↔ index x = z := by
  rw [cell, mem_univ_pi, Fin.forall_fin_two, funext_iff, Fin.forall_fin_two]
  change x 0 - (z 0 + (z 1 : ℝ) / 2) ∈ Ico (0 : ℝ) 1 ∧
    x 1 - z 1 * rowSpacing ∈ Ico (0 : ℝ) rowSpacing ↔
      ⌊x 0 - (⌊x 1 / rowSpacing⌋ : ℝ) / 2⌋ = z 0 ∧ ⌊x 1 / rowSpacing⌋ = z 1
  have row : x 1 - z 1 * rowSpacing ∈ Ico (0 : ℝ) rowSpacing ↔
      ⌊x 1 / rowSpacing⌋ = z 1 := by
    rw [mem_Ico, Int.floor_eq_iff, le_div_iff₀ rowSpacing_pos, div_lt_iff₀ rowSpacing_pos]
    constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith only [lo, hi]
  have col : x 0 - (z 0 + (z 1 : ℝ) / 2) ∈ Ico (0 : ℝ) 1 ↔
      ⌊x 0 - (z 1 : ℝ) / 2⌋ = z 0 := by
    rw [mem_Ico, Int.floor_eq_iff]
    constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith only [lo, hi]
  rw [row, col]
  constructor <;> rintro ⟨hc, hr⟩ <;> exact ⟨by simpa only [hr] using hc, hr⟩

private theorem cell_domain : IsAddFundamentalDomain shifts.range cell volume := by
  apply IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  intro x
  let v : shifts.range := ⟨shifts (index x), ⟨_, rfl⟩⟩
  refine ⟨-v, ?_, ?_⟩
  · change -(shifts (index x)) + x ∈ cell
    rw [add_comm, ← sub_eq_add_neg]
    exact (mem_cell x _).mpr rfl
  · intro w hw
    obtain ⟨z, hz⟩ := (-w).property
    have he : index x = z := by
      apply (mem_cell x z).mp
      rw [hz, AddSubgroup.coe_neg, sub_neg_eq_add, add_comm]
      exact hw
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hz.symm.trans (congrArg shifts he.symm))

private theorem cell_area : volume cell = ENNReal.ofReal rowSpacing := by
  simp [cell, Real.volume_pi_Ico, Fin.prod_univ_two]

/-- Repeating the origin under the two triangular lattice generators hits
every closed unit square. -/
def triangularCover : PeriodicCover 2 where
  periods := shifts.range
  countable := Set.countable_range shifts
  cell := cell
  fundamental := cell_domain
  positive := by rw [cell_area]; exact ENNReal.ofReal_pos.mpr rowSpacing_pos
  finite := by rw [cell_area]; exact ENNReal.ofReal_lt_top
  marks := {0}
  hit q := by
    obtain ⟨i, j, hit⟩ := triangular_hit q
    let v : shifts.range := ⟨triangularPoint i j, ⟨![i, j], rfl⟩⟩
    exact ⟨0, by simp, v, by rw [zero_add]; exact hit⟩

theorem triangularCover_cost : triangularCover.cost = 2 / Real.sqrt 3 := by
  simp only [PeriodicCover.cost, triangularCover, cell_area, Finset.card_singleton, Nat.cast_one]
  rw [ENNReal.toReal_ofReal rowSpacing_pos.le, rowSpacing, one_div, inv_div]

/-- The triangular lattice gives an unconditional upper bound on the density. -/
theorem density_upper : density 2 ≤ 2 / Real.sqrt 3 :=
  (density_le_periodic triangularCover).trans_eq triangularCover_cost

end SquarePacking.Piercing.Planar
