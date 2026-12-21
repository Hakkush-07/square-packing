module

public import SquarePacking.CubePacking.Sixteen.Assignments

/-! # Geometric exclusions for the sixteen-cube incidence lists -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen

open Seventeen (View)

/-- Send centred checker coordinates into the board of the actual packing. -/
def boardPoint (s : View) (reflected : Bool) (p : Point3) : Point3 := fun j =>
  let localPoint := if reflected then ![p 0, p 2, p 1] else p
  3/2 + Seventeen.sign (Seventeen.cornerAt s 7) j *
    ∑ i, if Seventeen.permute s i = j then localPoint i else 0

/-- Every coordinate in this set is in thousandths in common8.py. -/
def edgeEightProbes (s : View) (reflected : Bool) : Set Point3 :=
  {p | ∃ w ∈ ([0, 1/10, 3/20, 1/5, 1/4] : List ℝ),
    p = boardPoint s reflected ![1/2, -(1/5), w]}

def reachPoint (s : View) (reflected : Bool) : Point3 :=
  boardPoint s reflected ![13/25, 0, -(1/4)]

/-- Every entry with one of the specified local obstructions is impossible. -/
def Excludes (tests : List Obstruction) : Prop := ∀ {q} (o : Owners q) (e : Entry),
  e ∈ caseTable → e.obstruction ∈ tests → ∀ b, ¬Realizes o (e.inView b)

structure ProbeChecks : Prop where
  /-- One exclusion with all five probes missed by the repeated owner. -/
  repeatedProbe : ∀ {q} (o : Owners q) (e : Entry), e ∈ caseTable → e.obstruction = .edgeEight →
    ∀ b, Realizes o (e.inView b) → ∃ p ∈ edgeEightProbes o.view b, p ∈ (q (o.mid 7)).closedTile
  /-- Five exclusions, each missing one probe in the owner of edge 8 (5 after reflection). -/
  neighbourProbes : ∀ {q} (o : Owners q) (e : Entry), e ∈ caseTable → e.obstruction = .edgeEight →
    ∀ b, Realizes o (e.inView b) → edgeEightProbes o.view b ⊆
      (q (o.mid (if b then 5 else 8))).closedTile
  repeatedReach : ∀ {q} (o : Owners q), ThreeMarks o.view (q (o.mid 7)) 1 → CommonObstacles o →
    ∀ b, reachPoint o.view b ∈ (q (o.mid 7)).closedTile
  neighbourReach : ∀ {q} (o : Owners q) (b : Bool), ReachNeighbour o b →
    reachPoint o.view b ∈ (q (o.mid 0)).closedTile

structure LocalTests : Prop extends ProbeChecks where
  initialPairs : Excludes [.initialPair]
  pairedNeighbours : Excludes [.centralReach, .pairWall, .centralWall, .fixedPoint, .cycle,
    .edgeZero, .lastTwo]
  sideOwners : Excludes [.twoSides, .oneSide, .edgeNine, .edgeOne, .fourArrows, .centralUpper]

theorem Owners.impossible {q} (o : Owners q) (f : FaceTests) (a : AssignmentRules)
    (tests : LocalTests) : False := by
  obtain ⟨e, he, b, hr⟩ := o.enumerated f a
  have split : e.obstruction ∈ [.initialPair] ∨
      e.obstruction ∈ [.centralReach, .pairWall, .centralWall, .fixedPoint, .cycle,
        .edgeZero, .lastTwo] ∨
      e.obstruction ∈ [.twoSides, .oneSide, .edgeNine, .edgeOne, .fourArrows, .centralUpper] ∨
      e.obstruction = .edgeEight ∨ e.obstruction = .shortReach := by
    cases e.obstruction <;> decide
  rcases split with h | h | h | h | h
  · exact tests.initialPairs o e he h b hr
  · exact tests.pairedNeighbours o e he h b hr
  · exact tests.sideOwners o e he h b hr
  · obtain ⟨p, probe, hit⟩ := tests.repeatedProbe o e he h b hr
    have ne : o.mid 7 ≠ o.mid (if b then 5 else 8) := by
      intro eq
      have same := (o.same _ _).mp eq
      cases b <;> simp at same
    exact Set.disjoint_left.mp (o.apart ne) hit (tests.neighbourProbes o e he h b hr probe)
  · have ne : o.mid 7 ≠ o.mid 0 := fun eq => (by decide : ¬_) ((o.same 7 0).mp eq)
    exact Set.disjoint_left.mp (o.apart ne)
      (tests.repeatedReach o (o.threeMarks (o.commonFace f)) (hr.commonObstacles he) b)
      (tests.neighbourReach o b (hr.reachNeighbour he h))

end SquarePacking.CubePacking.Sixteen
