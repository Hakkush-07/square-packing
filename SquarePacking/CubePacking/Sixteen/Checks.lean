module

public import SquarePacking.CubePacking.Sixteen.Conflicts

/-! # Assembling the checked, normalized sixteen-cube cases -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

variable {q : Tiles}

def upperPoints (s : View) (b : Bool) : Set Point3 :=
  {p | ∃ v ∈ ([![50,350,500], ![150,250,500], ![-150,350,490], ![-50,250,490],
      ![-50,350,490], ![50,150,490], ![50,250,490], ![50,350,490],
      ![150,50,490], ![150,150,490], ![150,250,490]] : List Point3),
    p = boardPoint s b (fun i => v i / 1000)}

def upper (o : Sixteen.Owners q) (b : Bool) : Prop :=
  (∃ i, (∀ e, o.mid e ≠ i) ∧ upperPoints o.view b ⊆ (q i).closedTile) ∧
    ∃ p ∈ upperPoints o.view b, p ∈ (q (o.mid (if b then 5 else 8))).closedTile

def finalSide (o : Sixteen.Owners q) (b : Bool) : Prop :=
  Nonempty (Transfers q) ∨ blockedNine o b ∨
    shared o 7 (if b then 5 else 8) {boardPoint o.view b ![1/2, 0, 3/5]}

def OnRows (tests : List Obstruction)
    (conclusion : ∀ {q}, Sixteen.Owners q → Bool → Prop) : Prop :=
  ∀ {q} (o : Sixteen.Owners q) (e : Entry), e ∈ caseTable → e.obstruction ∈ tests →
    ∀ b, Realizes o (e.inView b) → conclusion o b

/-- Rows settled by direct width searches are kept separate from
forced points, the two rectangle obstructions and the curve test. -/
structure RowChecks : Prop extends ProbeChecks where
  initial : Excludes [.initialPair]
  width : Excludes [.centralReach, .pairWall, .centralWall, .edgeZero]
  fixed : OnRows [.fixedPoint] fixedTips
  cycle : OnRows [.cycle] fun {q} _ _ => Nonempty (Transfers q)
  last : OnRows [.lastTwo] fun o b =>
    shared o (if b then 6 else 9) (if b then 8 else 5) (lastProbes o.view b)
  sides : OnRows [.twoSides, .oneSide, .edgeNine] fun o b =>
    pairedSides o b ∨ shared o 7 11 (sideProbes o.view b)
  negative : OnRows [.edgeOne] finalSide
  group : OnRows [.fourArrows] blockedGroup
  central : OnRows [.centralUpper] upper

theorem RowChecks.localTests (h : RowChecks) : LocalTests := by
  refine ⟨h.toProbeChecks, h.initial, ?_, ?_⟩
  · intro q o e he which b physical
    have cases : e.obstruction ∈ [.centralReach, .pairWall, .centralWall, .edgeZero] ∨
        e.obstruction ∈ [.fixedPoint] ∨ e.obstruction ∈ [.cycle] ∨
        e.obstruction ∈ [.lastTwo] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which ⊢
      tauto
    rcases cases with w | w | w | w
    · exact h.width o e he w b physical
    · exact (h.fixed o e he w b physical).impossible
    · obtain ⟨T⟩ := h.cycle o e he w b physical
      exact T.impossible o.position
    · have := (h.last o e he w b physical).eq
      cases b <;> simp at this
  · intro q o e he which b physical
    have cases : e.obstruction ∈ [.twoSides, .oneSide, .edgeNine] ∨
        e.obstruction ∈ [.edgeOne] ∨ e.obstruction ∈ [.fourArrows] ∨
        e.obstruction ∈ [.centralUpper] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which ⊢
      tauto
    rcases cases with w | w | w | w
    · rcases h.sides o e he w b physical with c | c
      · exact c.impossible
      · have := c.eq
        simp at this
    · rcases h.negative o e he w b physical with branch | c | c
      · obtain ⟨T⟩ := branch
        exact T.impossible o.position
      · exact c.impossible
      · have := c.eq
        cases b <;> simp at this
    · exact (h.group o e he w b physical).impossible
    · obtain ⟨⟨i, ne, sub⟩, p, mem, hit⟩ := h.central o e he w b physical
      exact ne _ (o.position.unique hit (sub mem))

end SquarePacking.CubePacking.Sixteen
