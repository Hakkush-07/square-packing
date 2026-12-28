module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossReturns
public import SquarePacking.WastedSpace.SharpWaste.Gap.SweptBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining all three families of initial readings -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

/-- Split off the reset starts that follow gaps. Enlarging these to all
gap successors costs one copy of the longer return estimate. The margin
is fixed at 17 times the block scale. -/
theorem swept_total {β pad w : ℝ} (pa : 0 < a) (ps : 0 < S) (pb : 0 < b) (px : 0 < x)
    (T : ℕ → ℕ → ℝ≥0∞)
    (balance : (∑ i ∈ Msh.nodes.wholeStarts, Msh.sweptValue β (b ^ 2) pad w i (i + g)) ≤
      ((∑ i ∈ Msh.nodes.wholeStarts \ Msh.growth, T i (i + g)) +
        ∑ i ∈ Msh.gaps, T i (i + 1)) +
      ENNReal.ofReal ((12 + 168 * S + 2 * π * (5 + 180 * S) +
        (10 * S + 1 / a) * (4 + 4 * 17)) * b ^ 3 * x ^ 24))
    (across : (∑ i ∈ Msh.gaps, T (i + 1) (i + 1 + g)) ≤
      (∑ i ∈ Msh.gaps, T i (i + (1 + g))) +
      ENNReal.ofReal ((128 * S + 7 + (16 + 4 * 17) / a + 6 * π) * b ^ 3 * x ^ 24))
    (tested : ∀ (I : Finset ℕ) (j : ℕ),
      (I = (Msh.nodes.wholeStarts \ Msh.growth) \ Msh.gaps.image (· + 1) ∧ j = g) ∨
      (I = Msh.gaps ∧ (j = 1 ∨ j = 1 + g)) →
      (∑ i ∈ I, T i (i + j)) ≤ ENNReal.ofReal (8 * b ^ 3 * x ^ 24)) :
    (∑ i ∈ Msh.nodes.wholeStarts, Msh.sweptValue β (b ^ 2) pad w i (i + g)) ≤
      ENNReal.ofReal ((43 + 1016 * S + 156 / a + 2 * π * (8 + 180 * S)) * b ^ 3 * x ^ 24) := by
  let I := Msh.nodes.wholeStarts \ Msh.growth
  let J := Msh.gaps.image (· + 1)
  have reset := tested _ _ (.inl ⟨rfl,rfl⟩)
  have short := tested _ _ (.inr ⟨rfl,.inl rfl⟩)
  have long := tested _ _ (.inr ⟨rfl,.inr rfl⟩)
  have shift : (∑ i ∈ I ∩ J, T i (i + g)) ≤ ∑ i ∈ Msh.gaps, T (i + 1) (i + 1 + g) := by
    apply (Finset.sum_le_sum_of_subset (show I ∩ J ⊆ J from Finset.inter_subset_right)).trans_eq
    exact Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)
  apply balance.trans
  rw [← Finset.sum_inter_add_sum_sdiff I J]
  apply (add_le_add (add_le_add (add_le_add
    (shift.trans (across.trans (add_le_add long le_rfl))) reset) short) le_rfl).trans
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by apply le_of_eq; ring)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
