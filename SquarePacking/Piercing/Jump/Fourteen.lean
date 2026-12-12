module

public import SquarePacking.Piercing.Jump.Corners
public import SquarePacking.Piercing.Numbers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Fourteen marks beyond side 2 + 2√2/3

One opposite pair of displaced diamonds in each outer slab suffices.
Every point hitting a pair lies in just that slab. Otherwise a point
hits at most one test in each of at most two slabs. The twelve tests
therefore require six marks in addition to the eight corner marks.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking Jump Finset

variable {L : ℝ}

namespace Jump

/-- Slab axis, end of the interval, and direction of displacement. -/
private abbrev Test := Fin 3 × Bool × Bool

private def shift (s : Bool) : ℝ := if s then radius / 3 else -(radius / 3)

private def reaches (L : ℝ) (p : Point 3) (t : Test) : Prop :=
  slab L t.2.1 (p t.1) ∧
  |p (t.1 + 1) - L / 2 - shift t.2.2| + |p (t.1 + 2) - L / 2| ≤ radius

private theorem moved_diamond (hl : 2 + 4 * radius / 3 < L) (S : Finset (Point 3))
    (hit : IsUnavoidable L S) (t : Test) : ∃ p ∈ outside L S, reaches L p t := by
  obtain ⟨i, b, s⟩ := t
  let x := i + 1
  let y := i + 2
  have axes : ∀ k : Fin 3, k + 1 ≠ k + 2 ∧ k ≠ k + 1 ∧ k ≠ k + 2 := by decide
  obtain ⟨ne, hi, hj⟩ := axes i
  let c : Point 3 := fun j =>
    if j = x then L / 2 + shift s else if j = y then L / 2 else edge L b
  have hL : 2 < L := by linarith only [hl, radius_pos]
  have bounds {p : Point 3} (hp : p ∈ (diamond ne c).closedTile) :
      (|p x - L / 2 - shift s| + |p y - L / 2| ≤ radius) ∧
      (|p x - L / 2| + |p y - L / 2| ≤ 4 * radius / 3) ∧
      ∀ j, j ≠ x → j ≠ y → slab L b (p j) := by
    obtain ⟨h, ht⟩ := diamond_bounds ne hp
    have hxy : |p x - L / 2 - shift s| + |p y - L / 2| ≤ radius := by
      rw [sub_sub]
      simpa [c, x, y, ne.symm] using h
    refine ⟨hxy, ?_, fun j hx hy => by simpa [slab, c, hx, hy] using ht j hx hy⟩
    have hs : |shift s| = radius / 3 := by
      cases s <;> simp [shift, abs_of_pos (show 0 < radius / 3 by positivity [radius_pos])]
    have h₁ := abs_add_le (p x - L / 2 - shift s) (shift s)
    rw [sub_add_cancel, hs] at h₁
    linarith only [h₁, hxy]
  obtain ⟨p, hp, hq⟩ := hit (diamond ne c) (by
    intro p hp
    obtain ⟨_, hxy, ht⟩ := bounds hp
    have bound (j) : 0 ≤ p j ∧ p j ≤ L := by
      by_cases h : j = x ∨ j = y
      · have hr : 4 * radius / 3 ≤ 1 := by
          nlinarith only [radius_sq, sq_nonneg (radius - 3 / 4)]
        have ha : |p j - L / 2| ≤ 1 := by
          rcases h with h | h <;> rw [h] <;>
            linarith only [hr, hxy, abs_nonneg (p x - L / 2), abs_nonneg (p y - L / 2)]
        constructor <;> linarith only [hL, abs_le.mp ha]
      · exact (slab_bounds hL (ht j (not_or.mp h).1 (not_or.mp h).2)).1
    exact ⟨fun j => (bound j).1, fun j => (bound j).2⟩)
  obtain ⟨h, hxy, ht⟩ := bounds hq
  refine ⟨p, mem_outside.mpr ⟨hp, ?_⟩, ht i hi hj, h⟩
  intro ho
  unfold outer at ho
  linarith only [hl, ho x, ho y, hxy]

/-- Both displacements can be reached only within distance 2r/3 from
the centre in the transverse sum norm. -/
private theorem pair_excludes (hl : 2 + 4 * radius / 3 < L) {p : Point 3} {i : Fin 3} {b : Bool}
    (hf : reaches L p (i, b, false)) (ht : reaches L p (i, b, true))
    {j : Fin 3} (hj : outer L (p j)) : j = i := by
  let u := p (i + 1) - L / 2
  let v := p (i + 2) - L / 2
  have ha : |u + radius / 3| + |v| ≤ radius := by
    simpa [shift, u, v] using hf.2
  have hb : |u - radius / 3| + |v| ≤ radius := ht.2
  have hab : |u| + |v| ≤ 2 * radius / 3 := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith only [ha, le_abs_self (u + radius / 3)]
    · rw [abs_of_nonpos hu]
      linarith only [hb, neg_le_abs (u - radius / 3)]
  have axes : ∀ j i : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  rcases axes j i with h | rfl | rfl
  · exact h
  · change L / 2 - 1 ≤ |u| at hj
    linarith only [hl, hj, hab, abs_nonneg v]
  · change L / 2 - 1 ≤ |v| at hj
    linarith only [hl, hj, hab, abs_nonneg u]

private theorem at_most_two (hl : 2 + 4 * radius / 3 < L) {p : Point 3}
    (ho : ¬∀ i, outer L (p i)) (A : Finset Test) (ha : ∀ t ∈ A, reaches L p t) :
    A.card ≤ 2 := by
  have hL : 2 < L := by linarith only [hl, radius_pos]
  have axis (t) (h : t ∈ A) : outer L (p t.1) := (slab_bounds hL (ha t h).1).2
  by_cases inj : (A : Set Test).InjOn Prod.fst
  · obtain ⟨i, hi⟩ := not_forall.mp ho
    have h : A.card ≤ (univ.erase i).card := by
      apply card_le_card_of_injOn Prod.fst _ inj
      intro t ht
      exact mem_erase.mpr ⟨fun e => hi (e ▸ axis t ht), mem_univ _⟩
    simpa using h
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨⟨i, b, s⟩, hs, ⟨j, c, t⟩, ht, e, ne⟩ := inj
  change i = j at e
  subst j
  have h := ha _ hs
  have h' := ha _ ht
  have : b = c := slab_unique hL h.1 h'.1
  subst c
  have unique {k} (hk : outer L (p k)) : k = i := by
    cases s <;> cases t
    · exact (ne rfl).elim
    · exact pair_excludes hl h h' hk
    · exact pair_excludes hl h' h hk
    · exact (ne rfl).elim
  have bound : A.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun a : Test => a.2.2) (fun _ _ => mem_univ _)
    rintro ⟨j, d, u⟩ hu ⟨k, e, v⟩ hv eq
    have hj : j = i := unique (axis _ hu)
    have hk : k = i := unique (axis _ hv)
    subst j k
    have hd : d = e := slab_unique hL (ha _ hu).1 (ha _ hv).1
    change u = v at eq
    rw [hd, eq]
  simpa using bound

end Jump

theorem fourteen_le_card (hl : 2 + 2 * Real.sqrt 2 / 3 < L) (S : Finset (Point 3))
    (hit : ∀ q : UnitCube 3, q.closedTile ⊆ container 3 L → ∃ p ∈ S, p ∈ q.closedTile) :
    14 ≤ S.card := by
  classical
  have h : 2 + 4 * radius / 3 < L := by linarith only [hl, twice_radius]
  choose f hf ht using moved_diamond h S hit
  have n : (univ : Finset Test).card ≤ 2 * (outside L S).card := by
    apply card_le_mul_card_image_of_maps_to (fun t _ => hf t)
    intro p hp
    apply at_most_two h (mem_outside.mp hp).2
    intro t hmem
    rw [← (mem_filter.mp hmem).2]
    exact ht t
  have count : 12 ≤ 2 * (outside L S).card := by simpa [Test] using n
  have hc := corners_add (show 2 < L by linarith only [h, radius_pos]) S hit
  omega

theorem fourteen_le_closedNumber {L : ℝ} (hl : 2 + 2 * Real.sqrt 2 / 3 < L) :
    14 ≤ closedNumber 3 L := by
  obtain ⟨S, hit, card⟩ := closedNumber_attained 3 L
  exact (fourteen_le_card hl S hit).trans_eq card

end SquarePacking.Piercing
