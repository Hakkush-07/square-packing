module

public import SquarePacking.Finite.NineDeletions.Selectors

/-! # Moving a selector measure between boards

Reflections fold a tile into the lower left quarter. Its two coordinate
radii are at most 3/4. A retained corner of side k/2 + 3/4 therefore
supplies every tile on the side-k board, even if the source board is smaller.
-/

@[expose] public section

open Set Real

namespace SquarePacking.Finite.NineDeletions

open SevenDeletions SevenDeletions.Projection SixDeletions SixDeletions.Layout

variable {S D : Rows} {m k T : ℕ} {a b : ℝ}

/-- Once the centre lies in the lower left quarter, a margin of 3/4 suffices. -/
private theorem in_corner {q : UnitSquare} (inside : q.closedTile ⊆ rect a a)
    (x : q.center.1 ≤ a / 2) (y : q.center.2 ≤ a / 2) (room : a / 2 + 3 / 4 ≤ b) :
    q.closedTile ⊆ rect b b := by
  have norm : |cos q.angle| ^ 2 + |sin q.angle| ^ 2 = 1 := by
    rw [sq_abs, sq_abs, add_comm, sin_sq_add_cos_sq]
  have diag : |cos q.angle| + |sin q.angle| ≤ 3 / 2 := by
    nlinarith [sq_nonneg (|cos q.angle| - |sin q.angle|)]
  refine contained.mpr fun v hv => ⟨(contained.mp inside v hv).1, ?_⟩
  rcases hv with rfl | rfl <;> simp [upper, coord, radius] <;> linarith

private theorem tilted_turn {q : UnitSquare} (h : Tilted q) (a : ℝ) (i j : Bool) :
    Tilted (turn q a a i j) := by
  unfold Tilted turn
  dsimp
  split <;> simpa [Tilted] using h

private theorem fold (q : UnitSquare) (inside : q.closedTile ⊆ rect a a)
    (tilt : Tilted q) (room : a / 2 + 3 / 4 ≤ b) :
    ∃ i j, (turn q a a i j).closedTile ⊆ rect b b ∧ Tilted (turn q a a i j) := by
  have choose (x : ℝ) : ∃ i, depth a i x ≤ a / 2 := by
    rcases le_total x (a / 2) with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, show a - x ≤ a / 2 by linarith⟩
  obtain ⟨i, hi⟩ := choose q.center.1
  obtain ⟨j, hj⟩ := choose q.center.2
  refine ⟨i, j, in_corner ?_ hi hj room, tilted_turn tilt a i j⟩
  rw [turn_tile]
  intro p hp
  have h := inside hp
  exact ⟨depth_twice a i p.1 ▸ depth_range i h.1, depth_twice a j p.2 ▸ depth_range j h.2⟩

private theorem smaller {q : UnitSquare} (h : q.closedTile ⊆ rect b b) (hb : b ≤ a) :
    q.closedTile ⊆ rect a a :=
  fun _ hp => ⟨⟨(h hp).1.1, (h hp).1.2.trans hb⟩, ⟨(h hp).2.1, (h hp).2.2.trans hb⟩⟩

/-- A finite row inclusion in each reflected corner transfers full coverage.
The reflected copy used in the proof may depend on the tile. -/
theorem transfer (cover : Covers S m T) (room : (k : ℝ) / 2 + 3 / 4 ≤ b)
    (fit : b ≤ m) (copies : ∀ i j, Copies S D b k i j) : Covers D k T := by
  intro q inside tilt
  obtain ⟨i, j, box, tilted⟩ := fold q inside tilt room
  exact (cover _ (smaller box fit) tilted).trans ((copies i j).score_le box)

/-- Only tiles outside all four inherited corners need a new geometric lower bound. -/
def Outside (D : Rows) (k T : ℕ) (b : ℝ) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ rect k k → Tilted q →
    (∀ i j, ¬ (turn q k k i j).closedTile ⊆ rect b b) → (T : ℝ) ≤ score D q

theorem extend (cover : Covers S m T) (fit : b ≤ m)
    (copies : ∀ i j, Copies S D b k i j) (fresh : Outside D k T b) : Covers D k T := by
  intro q inside tilt
  by_cases h : ∃ i j, (turn q k k i j).closedTile ⊆ rect b b
  · obtain ⟨i, j, box⟩ := h
    exact (cover _ (smaller box fit) (tilted_turn tilt k i j)).trans ((copies i j).score_le box)
  · exact fresh q inside tilt fun i j box => h ⟨i, j, box⟩

end SquarePacking.Finite.NineDeletions
