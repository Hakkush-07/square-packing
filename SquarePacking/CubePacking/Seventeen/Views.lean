module

public import SquarePacking.CubePacking.Seventeen.Rules
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation

/-! # Signed views of the central cube

Change coordinates only for the finite graph. The packing itself never moves.
A view tells us which physical corner, face and edge each local label denotes.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen

abbrev View := Fin 6 × Vertex

def permute (s : View) : Direction → Direction :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] s.1

def cornerAt (s : View) (v : Vertex) : Vertex :=
  let b (i : Direction) := v.val / 2 ^ i.val % 2 * 2 ^ (permute s i).val
  Fin.ofNat 8 ((b 0 + b 1 + b 2) ^^^ s.2.val)

theorem permute_injective (s : View) : Function.Injective (permute s) := by
  intro i j
  decide +revert +kernel

theorem corner_injective (s : View) : Function.Injective (cornerAt s) := by
  intro i j
  decide +revert +kernel

theorem view_other : ∀ s v i, cornerAt s (other v i) = other (cornerAt s v) (permute s i) := by
  decide +kernel

def faceAt (s : View) (f : Face) : Face :=
  side (cornerAt s (if f.val % 2 = 0 then 0 else 7)) (permute s (.ofNat 3 (f.val / 2)))

def base (e : Edge) : Vertex :=
  let d := 2 ^ (e.val / 4)
  Fin.ofNat 8 (e.val % 4 % d + 2 * d * (e.val % 4 / d))

def along (e : Edge) : Direction := .ofNat 3 (e.val / 4)

def edgeAt (s : View) (e : Edge) : Edge :=
  edge (cornerAt s (base e)) (permute s (along e))

theorem edgeAt_eq : ∀ s v i, edgeAt s (edge v i) = edge (cornerAt s v) (permute s i) := by
  decide +kernel

theorem faceAt_eq : ∀ s v i, faceAt s (side v i) = side (cornerAt s v) (permute s i) := by
  decide +kernel

theorem face_injective (s : View) : Function.Injective (faceAt s) := by
  intro i j
  decide +revert +kernel

theorem edge_injective (s : View) : Function.Injective (edgeAt s) := by
  intro i j
  decide +revert +kernel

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
