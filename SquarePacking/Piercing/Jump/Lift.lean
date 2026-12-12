module

public import SquarePacking.Piercing.Jump.Extension

/-! # Lifting a jump from the two-by-two grid to larger cubic grids

Keep the piercing bound in a central subbox and add k unit intervals on
each axis. Every new grid cell costs a mark. In each of the 3k new slabs
a tilted square over the central box costs one more.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Jump

open HypercubePacking Finset

variable {B L : ℝ} {k : ℕ}

open Classical in
/-- The diamond tests are outside the subbox and avoid every grid cell.
Their one coordinate beyond B identifies both the axis and the slab. -/
private theorem new_tests (hb : 2 + radius < B) (hl : B + k < L)
    (S : Finset (Point 3)) (h : IsUnavoidable L S) :
    3 * k ≤ (S.filter fun p => p ∉ container 3 B ∧ ¬inGrid B p).card := by
  obtain ⟨c, bound, unique⟩ := extra_intervals hl
  let T := S.filter fun p => p ∉ container 3 B ∧ ¬inGrid B p
  have hB : 2 < B := by linarith only [radius_pos, hb]
  have hL : B ≤ L := by linarith only [hl, Nat.cast_nonneg (α := ℝ) k]
  have test (a : Fin 3 × Fin k) : ∃ p : T, |p.val a.1 - c a.2| ≤ 1 / 2 ∧
      ∀ j, j ≠ a.1 → p.val j ≤ B := by
    have axes : ∀ i : Fin 3, ∃ x y : Fin 3, x ≠ y ∧ i ≠ x ∧ i ≠ y ∧
        ∀ j, j ≠ i → j = x ∨ j = y := by decide +kernel
    obtain ⟨x, y, ne, hx, hy, rest⟩ := axes a.1
    let z : Point 3 := fun i => if i = a.1 then c a.2 else B / 2
    have bounds {p} (hp : p ∈ (diamond ne z).closedTile) :
        |p a.1 - c a.2| ≤ 1 / 2 ∧ ¬inGrid B p ∧
        ∀ j, j ≠ a.1 → 0 ≤ p j ∧ p j ≤ B := by
      obtain ⟨hd, ha⟩ := diamond_bounds ne hp
      simp only [z, hx.symm, hy.symm, ↓reduceIte] at hd
      refine ⟨by simpa [z] using ha _ hx hy, ?_, ?_⟩
      · intro hg
        have ox := hg x
        have oy := hg y
        unfold outer at ox oy
        linarith only [hb, hd, ox, oy]
      · intro j hj
        have ht : |p j - B / 2| ≤ 1 := by
          rcases rest j hj with e | e <;> rw [e] <;>
            linarith only [hd, radius_le_one, abs_nonneg (p x - B / 2), abs_nonneg (p y - B / 2)]
        constructor <;> linarith only [hB, abs_le.mp ht]
    obtain ⟨p, hp, hit⟩ := h (diamond ne z) (by
      intro p hp
      obtain ⟨hs, _, hi⟩ := bounds hp
      have coord (j) : 0 ≤ p j ∧ p j ≤ L := by
        by_cases e : j = a.1
        · subst j
          obtain ⟨h₁, h₂⟩ := bound _ _ hs
          exact ⟨by linarith, h₂⟩
        · exact ⟨(hi j e).1, (hi j e).2.trans hL⟩
      exact ⟨fun j => (coord j).1, fun j => (coord j).2⟩)
    obtain ⟨hs, hg, hi⟩ := bounds hit
    have hout : p ∉ container 3 B := fun h => (bound _ _ hs).1.not_ge (h.2 a.1)
    exact ⟨⟨p, mem_filter.mpr ⟨hp, hout, hg⟩⟩, hs, fun j hj => (hi j hj).2⟩
  choose p hp ho using test
  have inj : Function.Injective p := by
    intro a b eq
    have h := hp a
    rw [eq] at h
    have e : a.1 = b.1 := by
      by_contra ne
      exact (bound _ _ h).1.not_ge (ho b _ ne)
    rw [e] at h
    exact Prod.ext e (unique _ _ _ h (hp b))
  simpa [T] using Fintype.card_le_of_injective p inj

/-- The increase in cost beyond the grid grows by at least three per step. -/
theorem lift (hb : 2 + radius < B) (hl : B + k < L) :
    (2 + k) ^ 3 + (closedNumber 3 B - 8) + 3 * k ≤ closedNumber 3 L := by
  classical
  obtain ⟨S, h, hc⟩ := closedNumber_attained 3 L
  have hB : 2 < B := by linarith only [hb, radius_pos]
  have hL : B ≤ L := by linarith only [hl, Nat.cast_nonneg (α := ℝ) k]
  have cost : closedNumber 3 B ≤ (S.filter fun p => p ∈ container 3 B).card := by
    apply IsUnavoidable.bound (L := B)
    intro q hq
    obtain ⟨p, hp, hit⟩ := h q (hq.trans (Set.Icc_subset_Icc le_rfl (fun _ => hL)))
    exact ⟨p, mem_filter.mpr ⟨hp, hq hit⟩, hit⟩
  have grid := grid_extension hB hl S h
  have tests := new_tests hb hl S h
  have total := card_filter_add_card_filter_not (s := S) (fun p => p ∈ container 3 B)
  have split := card_filter_add_card_filter_not (s := S.filter fun p => p ∉ container 3 B)
    (inGrid B)
  simp only [filter_filter] at split
  have eight : 8 ≤ closedNumber 3 B := by
    simpa using grid_le_closedNumber 3 (m := 2) (L := B) (by simpa using hB)
  omega

end SquarePacking.Piercing.Jump
