module

public import SquarePacking.CubePacking.Sixteen.Board
public import SquarePacking.CubePacking.Sixteen.Geometry

/-! # Physical conflicts in the final rows, in either signed view -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

variable {q : Tiles}

/-- One search forces a hit in the set, while separate searches put
every element of the set in a different owner. -/
def shared (o : Sixteen.Owners q) (i j : Fin 12) (S : Set Point3) :=
  (∃ p ∈ S, p ∈ (q (o.mid i)).closedTile) ∧ S ⊆ (q (o.mid j)).closedTile

theorem shared.eq {o : Sixteen.Owners q} {i j S} (h : shared o i j S) :
    i = j ∨ (i = 7 ∧ j = 10) ∨ (i = 10 ∧ j = 7) := by
  obtain ⟨⟨p, mem, hit⟩, sub⟩ := h
  exact (o.same i j).mp (o.position.unique hit (sub mem))

/-- Row 14 of the paired list. The only two exits of edge 1 are
blocked by the positive half of group 2 and the rectangle of arrow 6. -/
def fixedTips (o : Sixteen.Owners q) (b : Bool) :=
  let t := boardPoint o.view b ![-(3/5), -(1/2), -(1/5)]
  let u := boardPoint o.view b ![-(3/5), 1/2, -(1/5)]
  (t ∈ (q (o.mid (if b then 2 else 1))).closedTile ∨
    u ∈ (q (o.mid (if b then 2 else 1))).closedTile) ∧
    t ∈ (q (o.mid (if b then 1 else 2))).closedTile ∧
    u ∈ (q (o.mid (if b then 9 else 6))).closedTile

theorem fixedTips.impossible {o : Sixteen.Owners q} {b} (h : fixedTips o b) : False := by
  obtain ⟨choice, h₁, h₂⟩ := h
  rcases choice with h | h
  · have := (o.same _ _).mp (o.position.unique h h₁)
    cases b <;> simp at this
  · have := (o.same _ _).mp (o.position.unique h h₂)
    cases b <;> simp at this

def lastProbes (s : View) (b : Bool) : Set Point3 :=
  {p | ∃ v ∈ ({1/10, 1/5} : Set ℝ), p = boardPoint s b ![-(13/25), v, 0]}

def sideProbes (s : View) (b : Bool) : Set Point3 :=
  {p | ∃ v ∈ ({11/20, 3/5} : Set ℝ), ∃ t ∈ ({0, 1/5} : Set ℝ),
    p = boardPoint s b ![1/2, v, t]}

/-- The ordinary alternative on edges 11 and 8. -/
def pairedSides (o : Sixteen.Owners q) (b : Bool) :=
  let P := {p | ∃ v ∈ ({11/20, 3/5} : Set ℝ), p = boardPoint o.view b ![1/2, v, 1/5]}
  let Q := {p | ∃ v ∈ ({11/20, 3/5} : Set ℝ), p = boardPoint o.view b ![1/2, -(1/5), v]}
  (∃ p ∈ P ∪ Q, p ∈ (q (o.mid 7)).closedTile) ∧
    P ⊆ (q (o.mid 11)).closedTile ∧ Q ⊆ (q (o.mid (if b then 5 else 8))).closedTile

theorem pairedSides.impossible {o : Sixteen.Owners q} {b} (h : pairedSides o b) : False := by
  obtain ⟨⟨p, hp, hit⟩, left, right⟩ := h
  rcases hp with h | h
  · have := (o.same _ _).mp (o.position.unique hit (left h))
    simp at this
  · have := (o.same _ _).mp (o.position.unique hit (right h))
    cases b <;> simp at this

/-- An assignment must hit one of these two segments. The rectangles
on the perpendicular edges already contain both segments. -/
theorem Owners.blocked (o : Sixteen.Owners q) {i j k : Fin 12} {f : Face}
    (v : Vertex) (d l : Direction) (ne : d ≠ l) (hi : edgeLabel i = edge v d)
    (hj : edgeLabel j = edge v l) (hk : edgeLabel k = edge (other v d) l)
    (hf : f = side v (third d l)) (ej : incident (edgeLabel j) f)
    (ek : incident (edgeLabel k) f) (ij : o.mid i ≠ o.mid j) (ik : o.mid i ≠ o.mid k)
    (test : takesFace o.view (edgeLabel i) f (q (o.mid i)))
    (wj : o.rectangles j) (wk : o.rectangles k) : False := by
  obtain ⟨p, hit, h⟩ := test.2.2 v d l ne hi.symm hf.symm
  rw [← hj, ← hk] at h
  rcases h with h | h
  · exact ij (o.position.unique hit (wings.segments_subset wj ej h))
  · exact ik (o.position.unique hit (wings.segments_subset wk ek h))

def blockedGroup (o : Sixteen.Owners q) (b : Bool) :=
  takesFace o.view (edgeLabel (if b then 5 else 8)) (if b then 4 else 2)
    (q (o.mid (if b then 5 else 8))) ∧
  o.rectangles (if b then 1 else 2) ∧ o.rectangles (if b then 3 else 4)

theorem blockedGroup.impossible {o : Sixteen.Owners q} {b} (h : blockedGroup o b) : False := by
  obtain ⟨test, wj, wk⟩ := h
  cases b
  · apply o.blocked 4 0 2 _ _ _ _ _ _ _ _ _ test wj wk
    all_goals first | decide | rw [Ne, o.same]; decide | unfold incident; decide +kernel
  · apply o.blocked 2 0 1 _ _ _ _ _ _ _ _ _ test wj wk
    all_goals first | decide | rw [Ne, o.same]; decide | unfold incident; decide +kernel

def blockedNine (o : Sixteen.Owners q) (b : Bool) :=
  takesFace o.view (edgeLabel (if b then 6 else 9)) (if b then 3 else 5)
    (q (o.mid (if b then 6 else 9))) ∧
  o.rectangles (if b then 5 else 8) ∧ o.rectangles 11

theorem blockedNine.impossible {o : Sixteen.Owners q} {b} (h : blockedNine o b) : False := by
  obtain ⟨test, wj, wk⟩ := h
  cases b
  · apply o.blocked 4 1 0 _ _ _ _ _ _ _ _ _ test wj wk
    all_goals first | decide | rw [Ne, o.same]; decide | unfold incident; decide +kernel
  · apply o.blocked 2 2 0 _ _ _ _ _ _ _ _ _ test wj wk
    all_goals first | decide | rw [Ne, o.same]; decide | unfold incident; decide +kernel

end SquarePacking.CubePacking.Sixteen
