import SquarePacking.Finite.EightDeletions

/- Evaluate the same reflected cost used by the packing theorem on the C input. -/

open SquarePacking.Finite.EightDeletions

private def readTable (k d : ℕ) (text : String) : Except String (Table k d) := do
  let header :: rows := (text.trimAscii.split '\n').toList | throw "empty table"
  unless header.trimAscii == s!"FINITE {k} {d} 4294967296".toSlice do
    throw "wrong board, mesh or density scale"
  let mut data := #[]
  for row in rows do
    let mut cells := #[]
    for word in row.split Char.isWhitespace do
      if word.isEmpty then continue
      let some x := word.toNat? | throw s!"bad entry {word}"
      if x > 2 ^ 35 then throw s!"entry out of range {x}"
      cells := cells.push x
    if h : cells.size = d * k / 2 then
      data := data.push (⟨cells, h⟩ : Vector Nat (d * k / 2))
    else throw s!"expected {d * k / 2} values per row"
  if h : data.size = d * k / 2 + k / 2 then
    let grid : Vector (Vector Nat (d * k / 2)) (d * k / 2 + k / 2) := ⟨data, h⟩
    return {
      area := fun i => (grid.get ⟨i.1.val, by omega⟩).get i.2
      line := fun i => (grid.get ⟨d * k / 2 + i.1.val, by omega⟩).get i.2
    }
  else throw s!"expected {d * k / 2} area and {k / 2} line rows"

private def checkBoard (k d expected slack : ℕ) : IO Unit := do
  let text ← IO.FS.readFile s!"verification/external/eight-deletions/cover_k{k}.txt"
  let table ← IO.ofExcept (readTable k d text)
  for i in List.finRange (d * k / 2) do
    for j in List.finRange i.val do
      let j := j.castLE i.isLt.le
      unless table.area (i, j) == table.area (j, i) do
        throw <| IO.userError s!"asymmetric area at ({i}, {j})"
  let cost := table.mass
  let count := k ^ 2 - 8
  unless cost == expected && slack > 0 && cost + slack == count * unitMass d do
    throw <| IO.userError s!"unexpected total {cost}"
  let entries := (d * k / 2 + k / 2) * (d * k / 2)
  IO.println s!"Side {k}: mass {cost}/{unitMass d} < {count}, all {entries} entries checked."

def main : IO Unit := do
  checkBoard 19 48 3493142014025008 6427419344
  checkBoard 20 24 969767858077376 1397621056
  checkBoard 21 24 1071195987314708 3216046060
