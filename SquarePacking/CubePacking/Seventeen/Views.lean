module

public import SquarePacking.CubePacking.Seventeen.Rules

/-! # Choosing a representative set of available corners

A signed view takes each admissible corner set to one of the masks
listed in the initial rules for the five- or six-tile case.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen

def ShapeMatch (a : Vertex → Bool) (six center : Bool) (s : View) (m : Fin 128) : Prop :=
  m ∈ shapes six ∧ needsCenter six m = center ∧
    ∀ v : Vertex, m.val.testBit v.val = a (cornerAt s v)

def population (a : Vertex → Bool) := (Finset.univ.filter (fun v => a v)).card

private def shapeCode (a : Vertex → Bool) (s : View) : Fin 128 :=
  Fin.ofNat 128 ((vertices.map fun v => if a (cornerAt s v) then 2 ^ v.val else 0).sum)

set_option maxHeartbeats 4000000 in
-- Exhaust all 256 corner sets and their signed coordinate views.
/-- All available sets of sizes two through four occur in the input to the
finite proof, up to a permutation and independent reflections of the axes. -/
theorem choose_view (a : Vertex → Bool) (six center : Bool)
    (ha : population a = (if six then 2 else 3) + center.toNat) :
    ∃ s m, ShapeMatch a six center s m := by
  suffices h : ∃ s, ShapeMatch a six center s (shapeCode a s) from
    h.imp fun s hs => ⟨_, hs⟩
  unfold ShapeMatch
  decide +revert +kernel

end SquarePacking.CubePacking.Seventeen
