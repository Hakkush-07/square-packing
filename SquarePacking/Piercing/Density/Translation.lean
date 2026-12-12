module

public import SquarePacking.Piercing.Numbers

/-! # Translating tiles between boxes -/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking.UnitCube

variable {d : ℕ}

/-- Translate the centre while preserving the entire frame. -/
def translate (q : UnitCube d) (v : Point d) : UnitCube d := ⟨q.center + v, q.orientation⟩

theorem mem_translate_closed {q : UnitCube d} {p v : Point d} :
    p ∈ (q.translate v).closedTile ↔ p - v ∈ q.closedTile := by
  have he : (q.translate v).coord p = q.coord (p - v) := by
    change q.frame (p - (q.center + v)) = q.frame (p - v - q.center)
    rw [add_comm q.center v, ← sub_sub]
  simp only [mem_closedTile, he]

end SquarePacking.HypercubePacking.UnitCube
