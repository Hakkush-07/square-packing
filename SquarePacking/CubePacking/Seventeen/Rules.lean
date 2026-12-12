module

public import SquarePacking.CubePacking.Seventeen.Graph

/-! # The two finite obstructions for seventeen tiles

The premises of a rule are simultaneous and its conclusions are alternatives.
An empty conclusion forbids the premises. We keep all directions of the special
edge and do not restrict the number of two-face tiles by hand.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Seventeen

open Atom

def vertices := List.finRange 8
def axes := List.finRange 3
def edges := List.finRange 12
def faces := List.finRange 6

/-- Representatives of the signed coordinate orbits of the available corners.
There are 8 - m available corners, plus one if there is a central tile. -/
def shapes (six : Bool) : List (Fin 128) :=
  if six then [3, 6, 24, 7, 25, 22] else [7, 25, 22, 15, 23, 27, 105, 30, 60]

def needsCenter (six : Bool) (s : Fin 128) : Bool :=
  !(s ∈ (shapes six).take 3)

def initial (six : Bool) : List Rule :=
  ⟨[], (shapes six).map shape⟩ :: (shapes six).flatMap fun s =>
    (if needsCenter six s then (⟨[shape s], [central]⟩ : Rule) else ⟨[shape s, central], []⟩) ::
    vertices.map fun v =>
      if s.val.testBit v.val then ⟨[shape s], [available v]⟩ else ⟨[shape s, available v], []⟩

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairs l

def unique (l : List Atom) : List Rule :=
  (pairs l).map fun (a, b) => ⟨[a, b], []⟩

/-- Face ownership is injective on different edge tiles. A central tile
occupies one face centre on each axis. -/
def faceBudget : List Rule :=
  (axes.map fun i => ⟨[central, used (side 0 i), used (side 7 i)], []⟩) ++
  faces.flatMap fun f =>
    unique (edges.map (owns · f)) ++ edges.map fun e => ⟨[owns e f], [used f]⟩

/-- Three arrows into a corner require at least one available neighbour. -/
def corners : List Rule :=
  vertices.flatMap fun v =>
    ⟨axes.map (arrow v), axes.map fun i => available (other v i)⟩ ::
    axes.flatMap fun i =>
      [⟨[arrow v i], [available v]⟩, ⟨[arrow v i], [directed (edge v i)]⟩]

def endpoints := vertices.flatMap fun v => axes.map (v, ·)

/-- On each edge choose an endpoint, an incident face, a whole shifted
triple, or a tile using at least two face centres. -/
def roles : List Rule :=
  endpoints.flatMap fun (v, i) =>
    let u := other v i
    let e := edge v i
    let walls := (axes.filter (· != i)).map (side v)
    if v < u then
      [⟨[], [arrow v i, arrow u i, triple v i, triple u i, multiple e] ++
            walls.map (assigned e)⟩,
       ⟨[hasTriple, multiple e], walls.map (owns e)⟩] ++
      walls.map fun f => ⟨[assigned e f], [owns e f]⟩
    else []

/-- Each complete triple costs two of the three spare units of weight.
Deleting any one face from the six must still leave a face for a multiple tile. -/
def exceptional : List Rule :=
  unique (endpoints.map fun (v, i) => triple v i) ++
  (endpoints.flatMap fun (v, i) =>
    [⟨[triple v i], [hasTriple]⟩, ⟨[triple v i], [available v]⟩] ++
    axes.map fun j => ⟨[triple v i, arrow v j], []⟩) ++
  edges.flatMap fun e => faces.map fun f =>
    ⟨[multiple e], (faces.filter (· != f)).map (owns e)⟩

def protection : List Rule :=
  endpoints.flatMap fun (v, i) =>
    [⟨[directed (edge v i)], [protects v i]⟩, ⟨[protects v i], [blocked v i]⟩]

/-- One oriented square. The current edge runs from v to u, the opposite
one from o to r. The near and far perpendiculars start at v and u.
A blocked point cannot belong to the corner tile at that end. -/
def square (v : Vertex) (i j : Direction) : List Rule :=
  let k := third i j
  let u := other v i
  let o := other v j
  let r := other u j
  let e := edge v i
  let near := edge v j
  let far := edge u j
  let opp := edge o i
  let x := side v k
  let b := assigned e x
  let green := [b, protects o i, protects u j, protects r j]
  let eff := [hasTriple, multiple e, owns e x, directed near]
  [-- A perpendicular pair and the two arrows meeting at a corner.
   ⟨[b, directed near, directed far], []⟩,
   ⟨[arrow v i, arrow v j, blocked u j, blocked o i], [available u, available o]⟩,
   -- Relay parts 1 and 3.
   ⟨[b, directed opp, directed near], [available v, available u, protects v i]⟩,
   ⟨[b, directed opp, protects u j], [available v, available u, blocked v i]⟩,
   -- Four-point relay and its extension when a far shifted mark is owned elsewhere.
   ⟨green, [available v, available u, protects v i]⟩,
   ⟨arrow u j :: green, [available v, protects v i]⟩,
   ⟨arrow u k :: green, [available v, protects v i]⟩,
   -- Both exclusions for an edge with exactly two face centres.
   ⟨owns e (side v i) :: eff, []⟩,
   ⟨owns e (side o j) :: assigned far (side u i) :: eff, []⟩]

def squares : List Rule :=
  endpoints.flatMap fun (v, i) => (axes.filter (· != i)).flatMap (square v i)

def fiveRules := faceBudget ++ corners ++ roles ++ exceptional ++ protection ++ squares

/-- With six tiles off the edges, the remaining eleven use at most six face
centres, or three if there is a central tile. Thus at least five of the six
possible arrows, or eight of the nine, must occur. A missing face forces all
six arrows in the first case. -/
def representatives : List Rule :=
  unique (edges.map extraEdge ++ faces.map extraFace) ++
  (endpoints.map fun (v, i) => ⟨[arrow v i, arrow (other v i) i], []⟩) ++
  (shapes true).flatMap fun s =>
    let flags := (endpoints.filter fun (v, _) => s.val.testBit v.val).map fun (v, i) => arrow v i
    ((pairs flags).map fun (p, q) => ⟨[shape s], [p, q]⟩) ++
    if needsCenter true s then [] else
      flags.flatMap fun p => faces.map fun f => ⟨[shape s], [p, used f]⟩

/-- A clean tile at a face centre must meet one of the two opposite
segments supplied by a pair of clean directed edges. -/
def oppositePairs : List Rule :=
  endpoints.flatMap fun (v, i) => (axes.filter (· != i)).map fun j =>
    let f := side v (third i j)
    let e := edge v i
    let g := edge (other v j) i
    ⟨[used f, directed e, directed g], [extraFace f, extraEdge e, extraEdge g]⟩

def sixRules := corners ++ representatives ++ oppositePairs

def rules (six : Bool) := initial six ++ if six then sixRules else fiveRules

end SquarePacking.CubePacking.Seventeen
