module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation

/-! # Labels and signed views of the central cube

The three sign bits of a vertex are in x, y, z order. A face fixes one bit
and an edge omits the bit along its direction. A signed view translates
local labels to physical labels while leaving the packing in place.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen

abbrev Vertex := Fin 8
abbrev Direction := Fin 3
abbrev Edge := Fin 12
abbrev Face := Fin 6

def other (v : Vertex) (i : Direction) : Vertex := Fin.ofNat 8 (v.val ^^^ 2 ^ i.val)

def side (v : Vertex) (i : Direction) : Face :=
  Fin.ofNat 6 (2 * i.val + v.val / 2 ^ i.val % 2)

def edge (v : Vertex) (i : Direction) : Edge :=
  let d := 2 ^ i.val
  Fin.ofNat 12 (4 * i.val + v.val % d + d * (v.val / (2 * d)))

def third (i j : Direction) : Direction := Fin.ofNat 3 (3 - i.val - j.val)

theorem edge_other : ∀ v i, edge (other v i) i = edge v i := by decide +kernel

theorem edges_distinct : ∀ v i w j, edge v i = edge w j ↔ i = j ∧ (v = w ∨ other v i = w) := by
  decide +kernel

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

end SquarePacking.CubePacking.Seventeen
