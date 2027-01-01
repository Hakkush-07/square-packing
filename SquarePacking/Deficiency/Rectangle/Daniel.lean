module

public import SquarePacking.Deficiency.Rectangle.Basic
public import SquarePacking.Geometry.Sqpack

/-! # The rectangle threshold in Evan Daniel's formulation -/

public section

open UnitSquarePacking.Conjectures

namespace SquarePacking

theorem gridOptimalRect_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    GridOptimalRect a b c ↔ c ≤ cStarRect a b := by
  rw [le_cStarRect_iff ha hb]
  constructor
  · intro h x y P
    exact h x y (packsRect_iff.mpr ⟨P⟩)
  · intro h x y hP
    obtain ⟨P⟩ := packsRect_iff.mp hP
    exact h P

end SquarePacking
