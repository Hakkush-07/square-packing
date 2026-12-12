import SquarePacking.HypercubePacking.Seven.AllocationCover
import SquarePacking.HypercubePacking.Seven.SimplexCover

/- Inputs shared by the Lean reductions and the two C++ traversals. -/

open SquarePacking.HypercubePacking.Seven

private def scale : ℕ := 10000
private def maxK := scale * allocationGrid
private def terms : ℤ := 5
private def limit : ℤ := 10077
private def c : Fin 5 → ℤ := ![7071, 2940, -625, 550, -300]

example (d : ℤ) : allocationScaled d =
    let N : ℤ := allocationGrid
    c 0 * N ^ 4 + d * (c 1 * N ^ 3 + d * (c 2 * N ^ 2 + d * (c 3 * N + c 4 * d))) := by
  simp [allocationScaled, c, sub_eq_add_neg]

example (x k low high : ℕ) : allocationLeaf x k low high ↔
    let N : ℤ := allocationGrid
    ((x : ℤ) + 1) * scale * N ^ 4 + k * (N ^ 2 - (x : ℤ) ^ 2) * N ^ 3 +
      terms * (high * (scale * N ^ 4 - allocationScaled ((x : ℤ) - high)) -
        (k : ℤ) * low * low * N ^ 3) ≤ limit * N ^ 5 := by rfl

example : AllocationCover ↔ ∀ x : ℕ, x < allocationGrid →
    ∃ k : ℕ, k ≤ maxK ∧ AllocationTree x k 0 allocationGrid := by rfl

/-- Computable rational version of each real starting coordinate. -/
private def coordinate (k : Fin 6) (j i : Axis) : ℚ :=
  if j.val ≤ k.val then
    if i.val ≤ j.val + 1 then 1 / ((j.val : ℚ) + 2) else 0
  else
    if i = 0 then 5 / 6 else if i.val ≤ j.val then 1 / (6 * (j.val : ℚ)) else 0

example (k : Fin 6) (j i : Axis) : (coordinate k j i : ℝ) = roots k j i := by
  by_cases h : j.val ≤ k.val
  · simp only [coordinate, roots, ite_eq_left h, dite_eq_left h, low, Fin.le_def, Fin.succ]
    split_ifs <;> push_cast <;> rfl
  · have hj : 1 ≤ j.val := by omega
    simp only [coordinate, roots, ite_eq_right h, dite_eq_right h, high, Fin.le_def, Fin.succ,
      Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
    split_ifs <;> push_cast <;> rfl

private def grid : ℕ := 2520
private def depth : ℕ := 44
private def D := grid * 2 ^ depth
private def S : ℕ := 10 ^ 9
private def factor := 1011 * (S / 1000)

example : SimplexCover ↔ ∀ k : Fin 6, SimplexTree depth (roots k) := by rfl

private theorem factor_eq : (factor : ℝ) / S = 1011 / 1000 := by
  norm_num [factor, S]

example (v : Vertices) : quadraticError v =
    (factor : ℝ) / S * (∑ i, gap (fun j => v j i)) + 2 * pairError v := by
  rw [factor_eq, quadraticError]

example (p : Vec) : G p =
    2 * (∑ a ∈ pairs, (p a.1 + p a.2) * pairRoot (p a.1) (p a.2)) -
    2 * ((factor : ℝ) / S) * ((∑ i, Real.sqrt (p i)) - 1) := by
  rw [factor_eq, G]

private def entry (k : Fin 6) (j i : Axis) : IO String := do
  let x := coordinate k j i * grid
  if x.den != 1 then throw (IO.userError s!"initial coordinate {x} is off grid")
  return toString x.num

def main : IO Unit := do
  IO.println s!"allocation N {allocationGrid} scale {scale} maxK {maxK} terms {terms} limit {limit}"
  IO.println s!"coefficients {String.intercalate " " ((List.ofFn c).map toString)}"
  IO.println s!"simplices 6 dimension 7 grid {grid} D {D} S {S} factor {factor}"
  for k in List.finRange 6 do
    IO.println s!"piece {k.val + 1}"
    for j in List.finRange 7 do
      let row ← (List.finRange 7).mapM (entry k j)
      IO.println (String.intercalate " " row)
