module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the part beyond a curved observation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace TraceGrid

variable {d s γ W r : ℝ}

/-- Away from a strip of twice the maximal rise, every point is
strictly on the requested side of the curved observation. -/
theorem one_side {v : Point → ℝ} (G : TransverseFlow v r) (slow : ∀ z, |v z| ≤ 4 * |γ|)
    (pd : 0 < d) (small : 196 * |γ| ≤ 1) (hs : |s| = d) (a : ℝ)
    {j : ℕ} {z : Point} (mem : z ∈ tube d s γ j (G.position (center d j) a))
    (out : z ∉ collar d γ j (G.position (center d j) a)) :
    z.2 ∈ uIoo (G.position z.1 a) (G.position z.1 a + 9 * s) := by
  rw [tube_eq,mem_panel] at mem
  rw [collar,mem_panel] at out
  have far := mt (fun h => And.intro mem.1 h) out
  have dy := abs_le.mp mem.2
  have gap := abs_le.mp (slope G slow a (j := j) (t := z.1) mem.1)
  have high := (rise_bounds pd.le small).2
  dsimp only at dy far
  rw [abs_le,not_and_or] at far
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    apply mem_uIoo_of_lt <;> rcases far with f|f <;> linarith
  rw [abs_of_nonpos h] at hs
  apply mem_uIoo_of_gt <;> rcases far with f|f <;> linarith

/-- The strips at all selected ends fit in half of the exceptional
area allowance. No separation assumption is needed for this charge. -/
theorem add_collars {J : Finset (ℕ × ℕ)} {E : Set Point} {ε : ℝ}
    (pd : 0 < d) (nw : 0 ≤ W) (ne : 0 ≤ ε) (width : (J.card : ℝ) * (16 * d) ≤ W)
    (thin : 13 * rise d γ ≤ ε ^ 3 * d / 28) (Y : ℕ × ℕ → ℝ)
    (me : MeasurableSet E) (bad : volume E ≤ ENNReal.ofReal (ε ^ 3 * (d * W) / 28)) :
    ∃ U : Set Point, MeasurableSet U ∧ E ⊆ U ∧ (∀ k ∈ J, collar d γ k.2 (Y k) ⊆ U) ∧
      volume U ≤ ENNReal.ofReal (ε ^ 3 * (d * W) / 14) := by
  let D (k : ℕ × ℕ) := collar d γ k.2 (Y k)
  have m : MeasurableSet (⋃ k ∈ J, D k) :=
    MeasurableSet.biUnion J.countable_toSet fun _ _ => measurableSet_Icc.prod measurableSet_Icc
  refine ⟨E ∪ ⋃ k ∈ J, D k,me.union m,subset_union_left,fun k hk z hz =>
    Or.inr (mem_iUnion₂.mpr ⟨k,hk,hz⟩),?_⟩
  have bound : volume (⋃ k ∈ J, D k) ≤ ENNReal.ofReal (ε ^ 3 * (d * W) / 28) := by
    apply (measure_biUnion_finset_le ..).trans
    have each (k) (_ : k ∈ J) : volume (D k) = ENNReal.ofReal (volume.real (D k)) :=
      (ofReal_measureReal (isCompact_Icc.prod isCompact_Icc).measure_ne_top).symm
    rw [Finset.sum_congr rfl each,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    exact (collar_area pd width γ Y).trans
      ((mul_le_mul_of_nonneg_right thin nw).trans_eq (by ring))
  apply ((measure_union_le ..).trans (add_le_add bad bound)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
