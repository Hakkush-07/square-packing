module

meta import Lean.Elab.Command

/-! # Integer weights of the fine corner and wall

The two fixed-size tables are read from the same file as the external verifier.
Their entries are densities in units of $10^{-10}$.
-/

@[expose] public section
namespace SquarePacking.Finite.FineGrid

namespace Table

def readRows (width : Nat) (lines : List String.Slice) :
    Except String (Vector (Vector Nat width) 116) := do
  let mut rows := #[]
  for line in lines do
    let mut row := #[]
    for word in line.split Char.isWhitespace do
      unless word.isEmpty do
        let some weight := word.toNat? | throw s!"invalid field16 entry '{word}'"
        row := row.push weight
    if h : row.size = width then
      rows := rows.push ⟨row, h⟩
    else
      throw s!"field16 row has {row.size} entries, expected {width}"
  if h : rows.size = 116 then return ⟨rows, h⟩
  else throw s!"field16 block has {rows.size} rows, expected 116"

def readTables : Except String (Vector (Vector Nat 116) 116 × Vector (Vector Nat 16) 116) := do
  let source := include_str "../../../verification/external/square-packing/data/field16.txt"
  let lines := (source.trimAscii.split '\n').toList
  return (← readRows 116 (lines.take 116), ← readRows 16 (lines.drop 116))

/- Emit the parsed integers as Lean literals so the kernel can evaluate the
finite window sums. Each row and the enclosing table have their sizes checked
by their vector types. -/
open Lean Elab Command in
run_cmd do
  let (corner, wall) ← IO.ofExcept readTables
  let table (name : String) (width : Nat) (rows : Array (Array Nat)) : CommandElabM Unit := do
    let tableName := Name.mkSimple name
    let mut rowNames := #[]
    for row in rows do
      let id := mkIdent (tableName.str s!"row{rowNames.size}")
      let entries := row.map (fun n => Syntax.mkNumLit (toString n))
      elabCommand (← `(@[expose] public def $id : Vector Nat $(quote width) :=
        ⟨⟨[$entries,*]⟩, rfl⟩))
      rowNames := rowNames.push id
    let id := mkIdent tableName
    elabCommand (← `(@[expose] public def $id : Vector (Vector Nat $(quote width)) 116 :=
      ⟨⟨[$rowNames,*]⟩, rfl⟩))
  table "cornerRows" 116 (corner.toArray.map (·.toArray))
  table "wallRows" 16 (wall.toArray.map (·.toArray))

def weights := (cornerRows, wallRows)

end Table

/-- The indices count cells inward from the two walls. -/
def cornerWeight (i j : Fin 116) : Nat := (Table.weights.1.get i).get j

/-- The first index is depth. The second is the phase measured from the end of the corner. -/
def wallWeight (i : Fin 116) (phase : Fin 16) : Nat := (Table.weights.2.get i).get phase

end SquarePacking.Finite.FineGrid
