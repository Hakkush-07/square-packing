module

public import SquarePacking.Finite.Goebel.Ring.Local
import SquarePacking.Finite.TileBounds
import Mathlib.Tactic.Linarith

/-! # Counting marked tiles and corner exceptions

Work in the frame of a core corner, with the two axes pointing outwards.
The geometric reduction supplies the offset bounds and, in the negative
case, an edge inequality, a finite row of missed marks and the local orientation.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Ring

open Set

def diagonal : Point := (1 / 5, 1 / 5)

/-- In decreasing offset order, the negative case uses the two edge
components in this frame. The last equality allows interchanging the
axes and changing edge signs without changing square membership. -/
def Ordered (q : UnitSquare) (X Y : ℝ) : Prop :=
  ρ / 2 < X ∧ X < 1 - ρ / 2 ∧ Y ≤ X ∧
  (Y < 0 → 1 / 2 < X ∧ ∃ c s : ℝ, 0 < s ∧ s ≤ c ∧ c ^ 2 + s ^ 2 = 1 ∧
    1 / 2 + s * (-Y) < c * X ∧ MarkFree X c s ∧
    max |(q.coord diagonal).1| |(q.coord diagonal).2| =
      max |-c * (X - 1 / 5) + s * (-Y + 1 / 5)| |s * (X - 1 / 5) + c * (-Y + 1 / 5)|)

def Exceptional (q : UnitSquare) : Prop :=
  Ordered q q.center.1 q.center.2 ∨ Ordered q q.center.2 q.center.1

private theorem Ordered.bound {q : UnitSquare} {X Y : ℝ} (h : Ordered q X Y)
    (dist : (diagonal.1 - q.center.1) ^ 2 + (diagonal.2 - q.center.2) ^ 2 =
      (X - 1 / 5) ^ 2 + (Y - 1 / 5) ^ 2) :
    1 / 2 - ρ < Y ∧ (ρ / 2 < Y ∨ diagonal ∈ q.closedTile) := by
  obtain ⟨hx, hx', _, neg⟩ := h
  rcases lt_or_ge Y 0 with hy | hy
  · obtain ⟨lo, c, s, pos, le, unit, edge, free, eq⟩ := neg hy
    obtain ⟨m, a, b⟩ := corner_slice lo hx' (neg_pos.mpr hy) pos le unit edge free
    have hit := max_le_iff.mp (eq.le.trans (max_le a b))
    exact ⟨by linarith, .inr ⟨abs_le.mp hit.1, abs_le.mp hit.2⟩⟩
  refine ⟨by linarith [rho_bounds.1], ?_⟩
  rcases lt_or_ge (ρ / 2) Y with k | k
  · exact .inl k
  · exact .inr (Finite.mem_of_sq_le (dist.le.trans (corner_disk hx hx' hy k).le))

private theorem large {q : UnitSquare} (h : Exceptional q) (miss : diagonal ∉ q.closedTile) :
    ρ / 2 < q.center.1 ∧ ρ / 2 < q.center.2 ∧
    q.center.1 < 1 - ρ / 2 ∧ q.center.2 < 1 - ρ / 2 := by
  rcases h with h | h
  · have k := h.bound (by unfold diagonal; dsimp; ring)
    exact ⟨h.1, k.2.resolve_right miss, h.2.1, h.2.2.1.trans_lt h.2.1⟩
  · have k := h.bound (by unfold diagonal; dsimp; ring)
    exact ⟨k.2.resolve_right miss, h.1, h.2.2.1.trans_lt h.2.1, h.2.1⟩

private theorem close {q r : UnitSquare} (h : Exceptional q) (miss : diagonal ∉ q.closedTile)
    (k : Exceptional r) (sep : Disjoint q.closedTile r.closedTile) : False := by
  obtain ⟨x, y, x', y'⟩ := large h miss
  have far := Finite.center_separation (sep.mono q.openTile_subset_closedTile
    r.openTile_subset_closedTile)
  rcases k with k | k
  · have a := k.bound (by unfold diagonal; dsimp; ring)
    exact far.not_gt (corner_close x y x' y' k.1 a.1 k.2.1 (k.2.2.1.trans_lt k.2.1))
  · have a := k.bound (by unfold diagonal; dsimp; ring)
    rw [add_comm] at far
    exact far.not_gt (corner_close y x y' x' k.1 a.1 k.2.1 (k.2.2.1.trans_lt k.2.1))

/-- Two tiles in the exceptional region of the same corner cannot be
strictly separated. -/
theorem corner_unique {q r : UnitSquare} (h : Exceptional q) (k : Exceptional r) :
    ¬ Disjoint q.closedTile r.closedTile := by
  intro sep
  by_cases a : diagonal ∈ q.closedTile
  · exact close k (disjoint_left.mp sep a) h sep.symm
  · exact close h a k sep

/-- The marks and the four local frames are geometric inputs. Each frame
expresses the same family in coordinates relative to its core corner. -/
structure Cover {ι : Type*} (tile : ι → UnitSquare) (m : ℕ) where
  mark : Fin m → Point
  frame : Fin 4 → ι → UnitSquare
  strict : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile
  localStrict : ∀ k, Pairwise fun i j =>
    Disjoint (frame k i).closedTile (frame k j).closedTile
  cover : ∀ i, (∃ j, mark j ∈ (tile i).closedTile) ∨ ∃ k, Exceptional (frame k i)

/-- One tile per mark, with at most one further tile at each of four corners. -/
theorem Cover.capacity {ι : Type*} [Fintype ι] {tile : ι → UnitSquare} {m : ℕ}
    (h : Cover tile m) : Fintype.card ι ≤ m + 4 := by
  let hits (i : ι) : Fin m ⊕ Fin 4 → Prop
    | .inl j => h.mark j ∈ (tile i).closedTile
    | .inr k => Exceptional (h.frame k i)
  have all (i : ι) : ∃ j, hits i j := by
    rcases h.cover i with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact ⟨.inl j, hj⟩
    · exact ⟨.inr k, hk⟩
  choose f hf using all
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    have a := hf i
    rw [he] at a
    have b := hf j
    revert a b
    cases f j with
    | inl l => exact fun a b => disjoint_left.mp (h.strict ne) a b
    | inr k => exact fun a b => corner_unique a b (h.localStrict k ne)
  simpa using Fintype.card_le_of_injective f inj

end SquarePacking.Goebel.Ring
