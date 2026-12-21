module

public import SquarePacking.Finite.SixDeletions.Layout

/-! # Checking the finite inputs to the wall extension

The external Lean runner evaluates this test on decoded data. All
indices controlling the infinite family are bounded here.
-/

@[expose] public section

namespace SquarePacking.Finite.SixDeletions

namespace Layout

def totalsCheck (A : Grid) : Bool :=
  arraySum A fixedRows fixedCols == fixedMass && arraySum A fixedRows period == widthStep &&
  arraySum A period fixedCols == heightStep && arraySum A period period == 0

def totals (A : Grid) (h : totalsCheck A = true) : LineTotals := by
  simp only [totalsCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨A, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

namespace Data

/-- A finite test for the two phase symmetries, the three mass sums,
the loss per line, and the minimum density on line 58. -/
def check (D : Data) : Bool :=
  ((List.range 59).all fun p => (List.range 10).all fun i =>
    D.horizontal p (9 - i) == D.horizontal p i) &&
  ((List.range 58).all fun j => (List.range 10).all fun i =>
    D.vertical j ((10 - i) % 10) == D.vertical j i) &&
  ((∑ j ∈ Finset.range 60, D.loss j) == reductions.sum) &&
  (size 141 140 (D.board 14 14) == 91987133530) &&
  (2 * size 68 10 D.H == widthStep) &&
  (2 * size 68 10 D.V + 2 * reductions.sum == heightStep) &&
  ((List.range 10).all fun i => decide (capDensity ≤ 10 * D.horizontal 58 i))

def Dense (D : Data) : Prop := ∀ i < 10, capDensity ≤ 10 * D.horizontal 58 i

theorem checked_of_check {D : Data} (h : D.check = true) : D.Checked ∧ D.Dense := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨⟨a, b, c, d, e, f⟩, g⟩

end Data
end Layout

end SquarePacking.Finite.SixDeletions
