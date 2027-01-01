module

public import SquarePacking.Geometry.Basic
public import Sqpack.Conjectures

/-! # Comparing the two packing representations

Evan Daniel's certificates use a rotated image of the closed unit square.
Our tiles use the inverse rotation. The definitions agree for arbitrary
rectangles and specialize to the square predicate `UnitSquarePacking.Packs`.
-/

public section

open Set UnitSquarePacking.Conjectures

namespace SquarePacking

private theorem certificate_tile_eq (q : UnitSquare) :
    UnitSquarePacking.unitSq q.center q.angle = q.closedTile := by
  rw [UnitSquarePacking.unitSq_eq_setOf]
  ext p
  simp only [UnitSquare.closedTile, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq, abs_le,
    UnitSquare.coord]

theorem packsRect_iff {n : ℕ} {x y : ℝ} :
    PacksRect n x y ↔ Nonempty (Packing (Fin n) x y) := by
  constructor
  · rintro ⟨c, a, hc, hd⟩
    let Q (i : Fin n) : UnitSquare := ⟨c i, a i⟩
    have he (i) : UnitSquarePacking.unitSq (c i) (a i) = (Q i).closedTile :=
      certificate_tile_eq (Q i)
    refine ⟨⟨Q, fun i => ?_, fun i j hij => ?_⟩⟩
    · simpa only [he, rect] using hc i
    · simpa only [he, UnitSquare.interior_closedTile] using hd hij
  · rintro ⟨P⟩
    refine ⟨fun i => (P.tile i).center, fun i => (P.tile i).angle, fun i => ?_, fun i j hij => ?_⟩
    · simpa only [certificate_tile_eq, rect] using P.contained i
    · simpa only [certificate_tile_eq, UnitSquare.interior_closedTile] using P.disjoint hij

theorem packs_iff {n : ℕ} {s : ℝ} :
    UnitSquarePacking.Packs n s ↔ Nonempty (Packing (Fin n) s s) :=
  packsRect_iff

end SquarePacking
