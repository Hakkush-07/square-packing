import SquarePacking.CubePacking.SideThree.Patch.Triangle.Certificate
import SquarePacking.CubePacking.SideThree.Transverse.Certificate
import SquarePacking.CubePacking.Seventeen.FaceTest.Certificate
import SquarePacking.CubePacking.Seventeen.EdgeSegments.Certificate

/-! Evaluate the exact predicates used in the four additional cover hypotheses. The
    search heuristics contribute only the witnesses read from disk. -/
open SquarePacking.CubePacking.Seventeen

private def parseTree : Nat → List String → Option (Transverse.Tree × List String)
  | 0, _ => none
  | _ + 1, "." :: a :: b :: c :: d :: e :: rest => do
    let m := Transverse.Mix.mk (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?) (← e.toNat?)
    return (.leaf m, rest)
  | n + 1, axis :: rest => do
    let i : Fin 3 ← match axis with
      | "x" => some 0
      | "y" => some 1
      | "z" => some 2
      | _ => none
    let (l, suffix) ← parseTree n rest
    let (r, suffix) ← parseTree n suffix
    return (.split i l r, suffix)
  | _, [] => none

private def checkBranches {α : Type} {n : Nat} (dir : System.FilePath) (file : String)
    (branchAt : Fin n → α) (check : α → Transverse.Tree → Transverse.Box → Bool) : IO Unit := do
  let data ← IO.FS.readFile (dir / file)
  let lines := (data.trimAscii.toString.splitOn "\n").toArray
  unless lines.size = n do
    throw <| IO.userError s!"{file}: expected {n} rows, got {lines.size}"
  let mut leaves := 0
  for i in List.finRange n do
    let tokens := lines[i.val]!.trimAscii.toString.splitOn " "
    let some (t, []) := parseTree 64 tokens
      | throw <| IO.userError s!"{file}: invalid tree in branch {i}"
    unless check (branchAt i) t Transverse.root do
      throw <| IO.userError s!"{file}: failed test in branch {i}"
    leaves := leaves + tokens.count "."
  IO.println s!"{file}: {n} branches, {leaves} leaves"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected a witness directory"
  let dir := System.FilePath.mk path
  let data ← IO.FS.readFile (dir / "triangle.txt")
  let triangle := data.toList.filter fun c => !c.isWhitespace
  unless triangle.all (fun c => "xyz-abcdefghij".toList.contains c) do
    throw <| IO.userError "triangle.txt: unexpected symbol"
  unless Patch.Triangle.replay 64 Patch.Triangle.root triangle == some [] do
    throw <| IO.userError "triangle.txt: invalid cover"
  IO.println s!"triangle.txt: {(triangle.length + 1) / 2} leaves"
  checkBranches dir "transverse.txt" Transverse.branchAt Transverse.Tree.check
  checkBranches dir "face.txt" FaceTest.branchAt FaceTest.check
  checkBranches dir "segments.txt" EdgeSegments.branchAt EdgeSegments.check
