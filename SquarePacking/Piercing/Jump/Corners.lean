module

public import SquarePacking.Piercing.Jump.Diamond
import Mathlib.Tactic.Linarith

/-! # Outer intervals, corner cubes and diamond tests -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Piercing.Jump

open HypercubePacking

variable {d : ℕ} {L : ℝ}

/-- Choose the centre of the left or right unit interval. -/
def edge (L : ℝ) (b : Bool) := if b then L - 1 / 2 else 1 / 2

def slab (L : ℝ) (b : Bool) (t : ℝ) := |t - edge L b| ≤ 1 / 2

def outer (L t : ℝ) := L / 2 - 1 ≤ |t - L / 2|

theorem slab_bounds (hl : 2 < L) {b : Bool} {t : ℝ} (h : slab L b t) :
    (0 ≤ t ∧ t ≤ L) ∧ outer L t := by
  obtain ⟨ha, hb⟩ := abs_le.mp h
  unfold outer
  cases b <;> simp [edge] at ha hb <;>
    exact ⟨⟨by linarith, by linarith⟩,
      by linarith [le_abs_self (t - L / 2), neg_le_abs (t - L / 2)]⟩

theorem slab_unique (hl : 2 < L) {a b : Bool} {t : ℝ} (ha : slab L a t) (hb : slab L b t) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [slab, edge, abs_le] at ha hb; linarith

/-- Marks for which at least one coordinate misses both outer intervals. -/
def outside (L : ℝ) (S : Finset (Point d)) : Finset (Point d) := by
  classical exact S.filter fun p => ¬∀ i, outer L (p i)

@[simp] theorem mem_outside {p : Point d} {S : Finset (Point d)} :
    p ∈ outside L S ↔ p ∈ S ∧ ¬∀ i, outer L (p i) := by
  classical
  simp only [outside, mem_filter]

/-- The 2^d disjoint corner cubes use marks separate from the diamond tests. -/
theorem corners_add (hl : 2 < L) (S : Finset (Point d))
    (hit : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.closedTile) :
    2 ^ d + (outside L S).card ≤ S.card := by
  classical
  let T := S.filter fun p => ∀ i, outer L (p i)
  have h (b : Fin d → Bool) : ∃ p ∈ T, ∀ i, slab L (b i) (p i) := by
    let q : UnitCube d := ⟨fun i => edge L (b i), .refl ℝ _⟩
    have bounds {p} (hp : p ∈ q.closedTile) (i) : slab L (b i) (p i) :=
      UnitCube.mem_closedTile.mp hp i
    obtain ⟨p, hp, hq⟩ := hit q (by
      intro p hp
      have h (i) := (slab_bounds hl (bounds hp i)).1
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩)
    exact ⟨p, mem_filter.mpr ⟨hp, fun i => (slab_bounds hl (bounds hq i)).2⟩, bounds hq⟩
  choose p hp he using h
  have hinj : Function.Injective (fun b => (⟨p b, hp b⟩ : ↥T)) := by
    intro a b eq
    have heq : p a = p b := congrArg Subtype.val eq
    exact funext fun i => slab_unique hl (he a i) (by rw [heq]; exact he b i)
  have hc : 2 ^ d ≤ T.card := by simpa using Fintype.card_le_of_injective _ hinj
  have heq : T.card + (outside L S).card = S.card :=
    card_filter_add_card_filter_not (fun p : Point d => ∀ i, outer L (p i))
  exact (Nat.add_le_add_right hc _).trans_eq heq

/-- In axes x and y place a central diamond. Along every other axis use the
chosen outer interval. The diamond misses every corner cube. -/
theorem diamond_hit (hl : 2 + radius < L) (S : Finset (Point d))
    (hit : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.closedTile)
    {x y : Fin d} (ne : x ≠ y) (b : Bool) :
    ∃ p ∈ outside L S, ∀ i, i ≠ x → i ≠ y → slab L b (p i) := by
  have hL : 2 < L := by linarith [radius_pos]
  let c : Point d := fun i => if i = x ∨ i = y then L / 2 else edge L b
  have bounds {p : Point d} (hp : p ∈ (diamond ne c).closedTile) :
      |p x - L / 2| + |p y - L / 2| ≤ radius ∧
      ∀ i, i ≠ x → i ≠ y → slab L b (p i) := by
    obtain ⟨hh, ht⟩ := diamond_bounds ne hp
    exact ⟨by simpa [c] using hh, fun i hi hj => by simpa [slab, c, hi, hj] using ht i hi hj⟩
  obtain ⟨p, hp, hq⟩ := hit (diamond ne c) (by
    intro p hp
    obtain ⟨h, ht⟩ := bounds hp
    have bound (i) : 0 ≤ p i ∧ p i ≤ L := by
      by_cases hi : i = x ∨ i = y
      · have he : |p i - L / 2| ≤ 1 := by
          rcases hi with hi | hi <;> rw [hi] <;>
            linarith only [h, radius_le_one, abs_nonneg (p x - L / 2), abs_nonneg (p y - L / 2)]
        constructor <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2]
      · exact (slab_bounds hL (ht i (not_or.mp hi).1 (not_or.mp hi).2)).1
    exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩)
  obtain ⟨h, ht⟩ := bounds hq
  refine ⟨p, mem_outside.mpr ⟨hp, ?_⟩, ht⟩
  intro ho
  unfold outer at ho
  linarith only [hl, ho x, ho y, h]

end SquarePacking.Piercing.Jump
