module

public import SquarePacking.Finite.FineGrid.Periods
meta import SquarePacking.Finite.FineGrid.Cells
meta import Mathlib.Tactic.Eval

/-! # Kernel check of the three-period strip in both directions -/

@[expose] public section
namespace SquarePacking.Finite.FineGrid

private def strip (w : ℕ → ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => w i (n - 1 - i)

private def runsFit (row : List ℕ) (n : ℕ) : Bool :=
  (List.range (n - 22)).all fun s =>
    decide ((∑ j ∈ Finset.range 23, row[s + j]?.getD 0) ≤ windowUnits)

private theorem aligned_of_strip {w : ℕ → ℕ → ℕ} {n : ℕ} {row : List ℕ}
    (cells : strip w n = row) (runs : runsFit row n = true) : AlignedBound w n := by
  intro s
  have h := of_decide_eq_true (List.all_eq_true.mp runs s.val (List.mem_range.mpr s.isLt))
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hs := s.isLt
  have hij : s.val + j < n := by omega
  simp [← cells, strip, List.getElem?_range hij]

-- The literals share each cell across the 23 runs which can contain it.
-- The kernel checks them against both coordinate profiles by definitional equality.
private def threePeriods : List ℕ := eval% strip xWallWeight 280

set_option maxRecDepth 8000 in
private theorem three_runs : runsFit threePeriods 280 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Definitional equality checks all 280 literals against both coordinate profiles.
theorem windowCertificate : WindowCertificate where
  horizontal := aligned_of_strip (row := threePeriods) rfl three_runs
  vertical := aligned_of_strip (row := threePeriods) rfl three_runs

end SquarePacking.Finite.FineGrid
