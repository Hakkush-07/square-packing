module

public import SquarePacking.CubePacking.Sections.Basic

/-! # Counting sections containing a whole unit square -/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking

/-- An extractable unit square contributes one to the count at this plane. -/
def UnitCube.squareIndicator (q : UnitCube) (z : ℝ) : ℝ := by
  classical exact if q.containsSquareAt z then 1 else 0

/-- Indices of tiles with a square in their section at a common height. -/
def Packing.squareTiles {ι : Type*} [Fintype ι] {L : ℝ} (P : Packing ι L) (z : ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i => (P.tile i).containsSquareAt z

theorem Packing.sum_squareIndicator {ι : Type*} [Fintype ι] {L : ℝ} (P : Packing ι L) (z : ℝ) :
    ∑ i, (P.tile i).squareIndicator z = ((P.squareTiles z).card : ℝ) := by
  classical exact Finset.sum_boole _ _

end SquarePacking.CubePacking
