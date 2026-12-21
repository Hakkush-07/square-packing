import SquarePacking.Piercing.SideThree.Twenty.Profiles

open SquarePacking.Piercing.SideThree.Twenty

private instance (x y : ℤ) : ∀ n : Fin 6, Decidable (plane n x y)
  | 0 | 1 | 2 | 3 | 4 | 5 => by simp only [plane]; infer_instance

private instance (p : Cell) (n : Fin 6) (outer : Bool) : Decidable (accepts n outer p) := by
  unfold accepts
  cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private def row (p : Cell) (n : Fin 6) (outer : Bool) := decide (accepts n outer p)

def main (args : List String) : IO Unit := do
  if args == ["--cells"] then
    let codes : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
    for x in codes do
      for y in codes do
        for z in codes do
          let p : Cell := ![x,y,z]
          let bits := (List.finRange 6).flatMap fun n =>
            [row p n true, row p n false]
          IO.println (String.ofList (bits.map fun b => if b then '1' else '0'))
    return
  for i in List.finRange 20 do
    IO.println s!"{offset i 0} {offset i 1} {offset i 2}"
  for (name, r) in [("A", Region.A), ("B", .B), ("C1", .C1), ("D", .D), ("C2", .C2)] do
    let b := r.bounds
    IO.println s!"{name} {(b 0).1} {(b 0).2} {(b 1).1} {(b 1).2} {(b 2).1} {(b 2).2}"
