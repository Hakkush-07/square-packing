module

public import SquarePacking.CubePacking.SideThree.Coordinates
import Mathlib.Tactic.Push

/-! # Representing a tile by a light mark

A tile with at most two light marks can be represented by a face centre
or by a shifted vertex paired with its edge midpoint. This choice
accounts for an edge owner in the six-tile case for seventeen cubes.
-/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

def location (s : View) : Light → Point3
  | .inl f => facePoint (faceAt s f)
  | .inr (v, i) => shifted (cornerAt s v) (permute s i)

def midpoint (s : View) (e : Edge) := edgePoint (edgeAt s e)

/-- A representative for a tile active at the edge midpoints. -/
def represents (q : UnitCube) (s : View) (p : Light) : Prop :=
  location s p ∈ q.closedTile ∧ match p with
  | .inl _ => True
  | .inr (v, i) => midpoint s (edge v i) ∈ q.closedTile ∧ (∀ f, ¬onFace q f) ∧
      ∀ j : Direction, j ≠ i →
        |q.center (permute s i) - 3 / 2| ≤
          sign (cornerAt s v) (permute s j) * (q.center (permute s j) - 3 / 2)

variable [Orientation.Cover]

/-- With at most two light marks and no face centre, a shifted mark comes
with the midpoint of its own edge, in every signed view. -/
theorem natural_pair (q : UnitCube) (s : View)
    (hq : q.closedTile ⊆ container 3) (hc : (light q).card ≤ 2) : ∃ p, represents q s p := by
  by_cases h : ∃ f, onFace q f
  · obtain ⟨f, hf⟩ := h
    obtain ⟨g, rfl⟩ := Finite.surjective_of_injective (face_injective s) f
    exact ⟨.inl g, hf, trivial⟩
  push Not at h
  obtain ⟨C⟩ := Chart.exists_chart q
  have ho := C.ordered hq
  obtain ⟨v, hw, hm, hd⟩ := C.pair ho ho.light_hit h hc
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective (corner_injective s) v
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective (permute_injective s) (C.p 2)
  refine ⟨.inr (u, i), ?_, ?_, h, ?_⟩
  · simpa only [location, hu, hi] using hw
  · simpa only [midpoint, edgeAt_eq, hu, hi] using hm
  · intro j hj
    rw [hu, hi]
    exact hd _ (hi ▸ (permute_injective s).ne hj)

end SquarePacking.CubePacking.Seventeen
