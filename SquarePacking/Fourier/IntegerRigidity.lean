module

public import SquarePacking.Fourier.RealRigidity

/-! # Sharp angular rigidity in integer rectangles -/

@[expose] public section
noncomputable section

namespace SquarePacking

/-- The single-mode energy estimate restricted to integer rectangles. -/
theorem exists_smallAngleRigidity : ∃ A > (0 : ℝ), SmallAngleRigidity A := by
  obtain ⟨A, hA, rigid⟩ := exists_realRectangleRigidity
  exact ⟨A, hA, rigid.integer⟩

end SquarePacking
