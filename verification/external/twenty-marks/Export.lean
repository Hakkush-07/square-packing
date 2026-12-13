import SquarePacking.Piercing.SideThree.Twenty.Data

open SquarePacking.Piercing.SideThree.Twenty

def main : IO Unit := do
  for i in List.finRange 20 do
    IO.println s!"{offset i 0} {offset i 1} {offset i 2}"
  for (name, r) in [("A", Region.A), ("B", .B), ("C1", .C1), ("D", .D), ("C2", .C2)] do
    let b := r.bounds
    IO.println s!"{name} {(b 0).1} {(b 0).2} {(b 1).1} {(b 1).2} {(b 2).1} {(b 2).2}"
