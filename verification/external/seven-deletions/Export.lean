import SquarePacking.Finite.SevenDeletions

/- Independently recompute the budgets in the Lean rows from the integer data.
   Neither this program nor the --inputs path of check.py replays geometry. -/
open SquarePacking.Finite.SevenDeletions

private def data := System.FilePath.mk "verification/external/seven-deletions/data"
private def scale : ℕ := 997920000

private def numbers (s : String) : IO (Array ℕ) := do
  let some ns := (s.splitToList Char.isWhitespace |>.filter (!·.isEmpty)).mapM String.toNat?
    | throw (IO.userError "expected natural numbers")
  return ns.toArray

private def verify (r : Row) : IO Unit := do
  let lines ← IO.FS.lines (data / s!"{r.count}.txt")
  let h ← numbers lines[0]!
  let k := h[0]!
  let uniform := h.size == 4
  let edge := if uniform then k * scale else h[3]!
  unless (uniform && h[2]! == 0 || h.size == 5) && k^2 == r.count + 7 &&
      r.denominator > 0 && edge*r.denominator == r.numerator*scale &&
      h.back! == r.target do
    throw (IO.userError s!"incorrect board or target at {r.count}")
  let cols := if uniform then k*h[1]! / 2 else h[2]! / 2
  let start := if uniform then 1 else 2
  let knots ← if uniform then pure #[] else numbers lines[1]!
  let mut mass := 0
  for i in [:cols] do
    let weights ← numbers lines[start+i]!
    unless weights.size == cols do throw (IO.userError "wrong row length")
    -- Four images of an ordinary middle row and eight of other rows.
    let copies := if i + 1 == cols then 4 else 8
    for j in [:cols] do
      let length := if uniform then scale else knots[j+1]! - knots[j]!
      mass := mass + copies * length * weights[j]!
  -- Shifted lines keep both reflected copies even at the midline.
  let skip := match k with
    | 11 | 12 => 2
    | 13 => 1
    | _ => 0
  if skip != 0 then
    let offset := start + cols
    let header ← numbers lines[offset]!
    let shifts := if k == 13 then 1 else 1 + 2 * header[0]!
    for line in lines[offset+skip:] do
      let words := (line.splitToList Char.isWhitespace).filter (!·.isEmpty)
      let some weights := (words.drop shifts).mapM String.toNat?
        | throw (IO.userError "invalid selector weights")
      unless weights.length == cols do throw (IO.userError "wrong selector row length")
      mass := mass + 8 * scale * weights.sum
  let mut disks := 0
  if k != 11 && k != 14 then
    for line in ← IO.FS.lines (data / s!"{r.count}.pts") do
      let point ← numbers line
      unless point.size == 3 do throw (IO.userError "invalid disk")
      disks := disks + 8 * point[2]!
  unless (mass + scale - 1) / scale == r.base && disks == r.disks do
    throw (IO.userError s!"incorrect costs at {r.count}")
  let residual := if k == 11 then (List.ofFn groupCap).sum else 0
  let fields := [r.count, r.numerator, r.denominator, r.target, r.base, r.disks, residual]
  IO.println (String.intercalate " " (fields.map toString))

def main : IO Unit := rows.forM verify
