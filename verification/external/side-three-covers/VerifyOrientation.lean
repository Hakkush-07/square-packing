import SquarePacking.CubePacking.SideThree.Orientation.Certificate

/-! Replay the orientation test shared by the 19-cube and 17-cube proofs. -/
open SquarePacking.CubePacking.Seventeen

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected the orientation witness file"
  let data ← IO.FS.readFile file
  let chars := data.toList.filter fun c => !c.isWhitespace
  unless chars.all (fun c => "bch.".toList.contains c) do
    throw <| IO.userError "orientation.txt: unexpected symbol"
  unless Orientation.replay 64 Orientation.root chars == some [] do
    throw <| IO.userError "orientation.txt: invalid cover"
  IO.println s!"orientation.txt: {chars.count '.'} leaves"
