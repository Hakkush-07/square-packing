import SquarePacking.Finite.EightDeletions

/- Read the same integer files as the C and C++ verifiers and evaluate the
   mass functions used in the packing theorems. -/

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

private def integers (line : String) : Except String (List ℤ) := do
  let mut data := #[]
  for token in line.split Char.isWhitespace do
    if token.isEmpty then continue
    let some z := token.toInt? | throw s!"bad integer {token}"
    data := data.push z
  return data.toList

private def readWitness (k n m : ℕ) (field points : String) : Except String (Witness k) := do
  let header :: rows := (field.trimAscii.split '\n').toList | throw "empty field"
  unless (← integers header.toString) == [k, n, target] && rows.length == n do
    throw "wrong side, row count or selector scale"
  let mut data : Array Entry := #[]
  for row in rows do
    let h :: a :: b :: f :: g :: c :: d :: weights ← integers row.toString
      | throw "incomplete shift"
    unless 0 < h && h ≤ 10 * k * 2^26 && h % (2^26) == 0 && weights.length == 10*k do
      throw "wrong height or segment count"
    unless [a,b,f,g,c,d].all (fun z => z.natAbs ≤ 5 * 2^26) do
      throw "excessive shift"
    for weight in weights, i in [:10*k] do
      unless 0 ≤ weight && weight ≤ 100000000 do throw "invalid weight"
      if weight > 0 then
        data := data.push ⟨.segment h.toNat i ⟨a,b,f,g,c,d⟩, weight.toNat⟩
  let count :: marks := (points.trimAscii.split '\n').toList | throw "empty point file"
  unless count.toNat? == some m && marks.length == m do throw "wrong point count"
  for mark in marks do
    let [x,y,w] ← integers mark.toString | throw "invalid point"
    unless 0 ≤ x && 0 ≤ y && max x y ≤ 20 * (k - 1 : ℕ) && 0 < w && w < target do
      throw "point or credit out of range"
    data := data.push ⟨.point x.toNat y.toNat, w.toNat⟩
  return ⟨data⟩

private def checkWitness (k n m expected : ℕ) : IO Unit := do
  let dir := s!"verification/external/eight-deletions/selectors/{k}"
  let rows ← IO.FS.readFile (dir ++ "/cover.txt")
  let marks ← IO.FS.readFile (dir ++ "/credits.txt")
  let w ← IO.ofExcept (readWitness k n m rows marks)
  let cost := w.mass
  let count := k^2 - 8
  unless cost == expected && cost < count * target do
    throw <| IO.userError s!"unexpected selector cost {cost}"
  IO.println s!"Side {k}: mass {cost}/{target} < {count}, {n} rows and {m} point credits."

def main : IO Unit := do
  checkWitness 17 1268 16 280378745800
  checkWitness 18 1346 8 315326047760
  checkBoard 19 48 3493142014025008 6427419344
  checkBoard 20 24 969767858077376 1397621056
  checkBoard 21 24 1071195987314708 3216046060
