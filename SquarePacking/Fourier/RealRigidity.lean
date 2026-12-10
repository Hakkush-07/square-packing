module

public import SquarePacking.Fourier.DiagonalRigidity
public import SquarePacking.Fourier.UpperBound
public import SquarePacking.Fourier.RealDetectorLower

/-! # Sharp angular rigidity in real rectangles -/

@[expose] public section
noncomputable section

namespace SquarePacking

/-- Small-angle rigidity on arbitrary rectangles from the diagonal mode. -/
theorem exists_realRectangleRigidity : ∃ A > (0 : ℝ), RealRectangleRigidity A := by
  obtain ⟨C, hC, δ, hδ, bound⟩ := exists_diagonal_energy_bound
  exact realRectangleRigidity_of_diagonal_energy hC hδ bound

end SquarePacking
