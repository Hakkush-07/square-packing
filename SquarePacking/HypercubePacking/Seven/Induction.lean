module

public import SquarePacking.HypercubePacking.Seven.Polar
import Mathlib.Tactic.NormNum

/-! # The column estimate through dimension seven

The small-entry hypothesis is needed only at order seven. Padding by an
identity block leaves the score of an existing column unchanged.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking.Seven

/-- The remaining seven-dimensional inequality has no row width restriction. -/
def SmallCase : Prop :=
  ∀ U : Fin 7 → Fin 7 → ℝ, Orthogonal U → ∀ j, (∀ i, U i j ^ 2 ≤ 5 / 6) → score U j ≤ 1

variable {d : ℕ}

private def pad (U : Fin d → Fin d → ℝ) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases 0 (U i)

private theorem orthogonal_pad {U : Fin d → Fin d → ℝ} (h : Orthogonal U) :
    Orthogonal (pad U) := by
  intro i k
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    simp [Fin.sum_univ_succ, pad, h _ _, Ne.symm (Fin.succ_ne_zero _)]

private theorem small_of_le (small : SmallCase) (hd : d ≤ 7) :
    ∀ U : Fin d → Fin d → ℝ, Orthogonal U → ∀ j, (∀ i, U i j ^ 2 ≤ 5 / 6) → score U j ≤ 1 := by
  induction hd using Nat.decreasingInduction with
  | self => exact small
  | of_succ d _ ih =>
    intro U hU j h
    have hs (i) : pad U i j.succ ^ 2 ≤ 5 / 6 := by
      cases i using Fin.cases
      · norm_num [pad]
      · next i => simpa [pad] using h i
    simpa [score, width, Fin.sum_univ_succ, pad] using ih (pad U) (orthogonal_pad hU) j.succ hs

/-- The polar step handles large entries. All other columns can be padded to order seven. -/
theorem score_bound (small : SmallCase) {d : ℕ} (hd : d ≤ 7)
    {U : Fin d → Fin d → ℝ} (hU : Orthogonal U) (hw : ∀ i, width U i ≤ 2)
    (j : Fin d) : score U j ≤ 1 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    by_cases h : ∀ i, U i j ^ 2 ≤ 5 / 6
    · exact small_of_le small hd U hU j h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact polar hd hU hw (fun _ hV => ih (Nat.le_of_succ_le hd) hV) (le_of_not_ge hi)

end SquarePacking.HypercubePacking.Seven
