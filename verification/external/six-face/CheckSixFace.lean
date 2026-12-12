import SquarePacking.CubePacking.SixFace.Certificate

/-! Check the two recorded witnesses for `SixFace.Replay` using the exact predicate in Lean. -/

open SquarePacking.CubePacking.SixFace

private def verify (file : System.FilePath) (mode : Cut) (expected : Nat) : IO Unit := do
  let input := (← IO.FS.readFile file).toList.filter (! ·.isWhitespace)
  unless check mode input do
    throw <| IO.userError s!"Invalid orientation tree in {file}"
  let leaves := input.countP (· != '+')
  unless leaves == expected do
    throw <| IO.userError s!"Expected {expected} leaves in {file}, found {leaves}"
  IO.println s!"{file} passed ({leaves} leaves)"

def main : IO Unit := do
  let dir : System.FilePath := "verification/external/six-face"
  verify (dir / "half-strip.txt") .halfStrip 2044
  verify (dir / "one-plane.txt") .onePlane 10408
