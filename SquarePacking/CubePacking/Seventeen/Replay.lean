module

public meta import Lean.Elab.Tactic.Basic
public meta import SquarePacking.CubePacking.Seventeen.Rules
public import SquarePacking.CubePacking.Seventeen.Rules

/-! # Building a resolution proof term from pivot and reference data -/

public meta section
namespace SquarePacking.CubePacking.Seventeen.Resolution
open Lean Elab Tactic

/-- Assemble the proof using the actual clauses of the cube problem. The first
number on each line is a starting clause. Each following number packs a clause
reference in the high bits and a signed pivot in the low ten bits. -/
elab "resolve_cube " m:num : tactic => do
  let six := m.getNat == 6
  let trace := if six then include_str "Six.trace" else include_str "Five.trace"
  let rest := trace.splitOn "\n"
  let input := ((rules six).map Rule.encode).toArray
  let w := mkBVar 1
  let mut tails := #[mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)]
  for c in input.reverse do
    tails := tails.push (mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat)
      (mkRawNatLit c) tails.back!)
  let mut hs : Array (Nat × Expr) := #[]
  let mut h := mkBVar 0
  for i in [:input.size] do
    let t := tails[input.size - 1 - i]!
    let c := input[i]!
    hs := hs.push (c, mkApp4 (mkConst ``head) w (mkRawNatLit c) t h)
    h := mkApp4 (mkConst ``tail) w (mkRawNatLit c) t h
  for line in rest do
    if line.isEmpty then continue
    let j :: links := (line.splitOn " ").map String.toNat! | throwError "missing initial clause"
    let mut r := hs[j]!
    for link in links do
      let a := hs[link / 1024]!
      let p := link / 2 % 512
      let (x, y) := if link % 2 == 0 then (r, a) else (a, r)
      let pr := mkApp6 (mkConst ``resolve_sound) w (mkRawNatLit x.1) (mkRawNatLit y.1)
          (mkRawNatLit p) x.2 y.2
      r := (resolve p x.1 y.1, pr)
    hs := hs.push r
  let bad := mkApp2 (mkConst ``absurdEmpty) w hs.back!.2
  let W ← mkArrow (mkConst ``Nat) (mkSort 0)
  let e := mkLambda `w .default W (mkLambda `h .default (mkApp2 (mkConst ``Models)
    (mkBVar 0) tails.back!) bad)
  unless hs.back!.1 == 0 do throwError "final clause is not empty"
  let g ← getMainGoal
  g.assign e
  replaceMainGoal []

end SquarePacking.CubePacking.Seventeen.Resolution
