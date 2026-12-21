module

public import SquarePacking.Finite.SixDeletions.Wall
public import SquarePacking.Finite.SixDeletions.CapLine

/-! # Uniform coverage from a fixed pair of local measures

The remaining tile tests are all on one finite corner and three periods
of one wall. The comparison no longer ranges over input rectangles.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.SixDeletions

namespace Layout.Data

variable {D : Data} {a b : ℕ}

private theorem base_eq (h : D.Checked) (L : LineTotals) (ha : 14 ≤ a) (hb : 14 ≤ b)
    (q : UnitSquare) :
    (field h L ha hb).base q.closedTile = D.price a b q.closedTile := by
  unfold Lines.base field
  dsimp only
  rw [lines_real _ _ _ q.isClosed_closedTile.measurableSet]
  rfl

/-- A finite array test suffices for comparison on every rectangle. -/
theorem Checked.comparison (h : D.Checked) (L : LineTotals) (ha : 14 ≤ a) (hb : 14 ≤ b) :
    Comparison (field h L ha hb) D.refs where
  corner q i j hq near := by
    rw [base_eq]
    exact corner_compare h ha hb q i j hq near
  horizontal q j hq pose := by
    rw [base_eq]
    exact wall_compare h hb q j hq pose
  vertical q i hq pose := by
    rw [base_eq, ← price_transpose D q a b]
    apply wall_compare h ha (transpose q) i
    · rw [transpose_tile]
      exact fun _ hp => ⟨(hq hp).2, (hq hp).1⟩
    · rw [transpose_tile]
      exact fun _ hp => ⟨(pose _ hp).2, (pose _ hp).1⟩

theorem Checked.uniform (h : D.Checked) (L : LineTotals) (localChecks : LocalChecks D.refs) :
    Uniform :=
  ⟨D.refs, L, localChecks, fun _ _ ha hb => ⟨field h L ha hb, h.comparison L ha hb⟩⟩

end Layout.Data

/-- Only the two pose domains remain after the finite array checks. -/
theorem Layout.uniform_of_check {A : Layout.Grid} {D : Layout.Data}
    (seed : Layout.totalsCheck A = true) (layout : D.check = true)
    (poses : PoseChecks D.refs) : Uniform := by
  obtain ⟨checked, dense⟩ := Layout.Data.checked_of_check layout
  exact checked.uniform (Layout.totals A seed) ⟨poses, dense.line58⟩

end SquarePacking.Finite.SixDeletions
