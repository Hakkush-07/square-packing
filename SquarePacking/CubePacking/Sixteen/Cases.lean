module

public import SquarePacking.CubePacking.Sixteen.Table

/-! # Exhausting the incidence lists under the face-count and assignment rules -/

@[expose] public section
namespace SquarePacking.CubePacking.Sixteen

def allRows : List Row := do
  let a ← List.range 2
  let k ← List.range (3 - a)
  let s ← cornerChoices a
  rowsAt a k s

theorem Choices.mem_allRows {c : Choices} (h : c.Legal) : c.row ∈ allRows :=
  List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le h.central),
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (c.counts h).1,
      List.mem_flatMap.mpr ⟨_, h.corners, c.mem_rowsAt h⟩⟩⟩

def tableRows : List Row :=
  caseTable.flatMap fun entry => [entry.row, entry.reflected]

namespace Reflection

def remap (value size : Nat) (perm : Nat → Nat) : Nat :=
  mask (((List.range size).filter value.testBit).map perm)

def swapVertex (v : Nat) : Nat := v % 2 + 2 * (v / 4) + 4 * (v / 2 % 2)

def swapFace (f : Nat) : Nat := if f < 2 then f else if f < 4 then f + 2 else f - 2

def swapEdge (e : Nat) : Nat :=
  let p := endpoints[e]!
  endpoints.idxOf (swapVertex p.1, swapVertex p.2)

end Reflection

open Reflection in
def Row.swapYZ (r : Row) : Row :=
  let faces := fun p => 6 * swapEdge (p / 6) + swapFace (p % 6)
  ⟨remap r.available 8 swapVertex, remap r.arrows 12 swapEdge,
    remap r.faces 72 faces, remap r.pairs 72 faces,
    remap r.groups 96 fun p => 8 * swapEdge (p / 8) + swapVertex (p % 8)⟩

def Row.pairedFaces (r : Row) : Nat := (List.range 72).countP r.pairs.testBit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- Check every recorded reflection and the counts in the two branches.
theorem caseTable_counts : caseTable.length = 194 ∧ (caseTable.map Entry.row).Nodup ∧
    (caseTable.all fun e => decide (e.reflected = e.row.swapYZ)) = true ∧
    caseTable.countP (fun e => e.row.pairedFaces == 0) = 22 ∧
    caseTable.countP (fun e => e.row.pairedFaces == 2) = 106 ∧
    caseTable.countP (fun e => e.row.pairedFaces == 4) = 66 ∧
    caseTable.countP (fun e => decide (e.obstruction = .initialPair)) = 140 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
-- Evaluate the reverse lookup for every representative and its reflection.
/-- Each listed representative occurs in the search, and its reflected row
cannot be a different listed representative. -/
theorem caseTable_orbits : (caseTable.all fun e => decide (e.row ∈ allRows) &&
    (decide (e.row = e.reflected) || !decide (e.reflected ∈ caseTable.map Entry.row))) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
-- Evaluate the finite incidence search and its table lookup in the kernel.
private theorem complete : (allRows.all fun row => decide (row ∈ tableRows)) = true := by
  decide +kernel

/-- A legal assignment occurs in a concrete checker row, up to exchanging y and z. -/
theorem Choices.classified {c : Choices} (h : c.Legal) :
    ∃ entry ∈ caseTable, c.row = entry.row ∨ c.row = entry.reflected := by
  have hr := of_decide_eq_true (List.all_eq_true.mp complete _ (c.mem_allRows h))
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp (show c.row ∈ tableRows from hr)
  exact ⟨e, he, by simpa using hm⟩

end SquarePacking.CubePacking.Sixteen
