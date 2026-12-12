module

public import SquarePacking.CubePacking.Seventeen.Rules
import SquarePacking.CubePacking.Seventeen.Replay

/-! # Exhaustion of both possible edge assignment cases

The generated proof terms contain applications of the resolution theorem.
The Lean kernel compares the starting clauses to the rules on the cube graph.
-/

public section

namespace SquarePacking.CubePacking.Seventeen

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Build the proof term for the 40,837 binary resolution steps.
private theorem refuteFive : ∀ w, Resolution.Models w ((rules false).map Rule.encode) → False := by
  resolve_cube 5

set_option maxRecDepth 12000 in
private theorem refuteSix : ∀ w, Resolution.Models w ((rules true).map Rule.encode) → False := by
  resolve_cube 6

theorem no_assignment (six : Bool) (w : Atom → Prop) (h : Valid w (rules six)) : False := by
  cases six
  · exact refuteFive _ h.models
  · exact refuteSix _ h.models

end SquarePacking.CubePacking.Seventeen
