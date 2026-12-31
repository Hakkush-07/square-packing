module

public import SquarePacking.SquareCovering.Rigidity.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping enough low-cost rows for the stripe test -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {S L T : ℝ} {a : ℝ → ℝ}

theorem sum_blocks_le (hs : 0 < S) (hi : Integrable a) (hp : ∀ y, 0 ≤ a y)
    (s : Finset ℕ) :
    (∑ j ∈ s, ∫ y in block S j, a y) ≤ ∫ y, a y := by
  rw [← integral_biUnion_finset s (s := block S) (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ _ ne => blocks_disjoint hs ne) (fun _ _ => hi.integrableOn)]
  exact setIntegral_le_integral hi (ae_of_all _ hp)

/-- Discard expensive blocks and the top remainder. On the others
the test retains at least a quarter of the total height. -/
theorem good_blocks (hs : 0 < S) (hl : 4 * S ≤ L) (ht : 0 < T)
    (hi : Integrable a) (hp : ∀ y, 0 ≤ a y) (cost : 4 * (∫ y, a y) ≤ T * L) :
    ∃ s : Finset ℕ, L / 4 ≤ (∫ y in Icc 0 L, cutoff S s y) ∧
      ∀ j ∈ s, (∫ y in block S j, a y) ≤ T * S := by
  let N := ⌊L / S⌋₊
  let J := Finset.range N
  let price (j : ℕ) := ∫ y in block S j, a y
  let s := J.filter (fun j => price j ≤ T * S)
  have sub : s ⊆ J := Finset.filter_subset _ _
  have le : (N : ℝ) * S ≤ L :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (by linarith) hs.le))
  have rem : L < (N + 1 : ℝ) * S := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have cheap (j : ℕ) (hj : j ∈ s) : price j ≤ T * S := (Finset.mem_filter.mp hj).2
  have inside (j : ℕ) (hj : j ∈ s) : block S j ⊆ Icc 0 L := by
    have k : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.mp (sub hj))
    intro y hy
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hs.le).trans hy.1.le, by
      linarith only [le, hy.2, mul_le_mul_of_nonneg_right k hs.le]⟩
  have lower (j : ℕ) (hj : j ∈ J \ s) : T * S ≤ price j := by
    obtain ⟨h, out⟩ := Finset.mem_sdiff.mp hj
    exact le_of_not_ge fun e => out (Finset.mem_filter.mpr ⟨h, e⟩)
  have lost := (Finset.sum_le_sum lower).trans (sum_blocks_le hs hi hp _)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset sub, Nat.cast_sub
    (Finset.card_le_card sub), show J.card = N from Finset.card_range _] at lost
  refine ⟨s, le_trans ?_ (cutoff_mass hs inside), cheap⟩
  apply le_of_mul_le_mul_left _ ht
  linarith only [lost, cost, mul_le_mul_of_nonneg_left hl ht.le, mul_lt_mul_of_pos_left rem ht]

end Rigidity

end SquarePacking.SquareCovering
