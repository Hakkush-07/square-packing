module

public import SquarePacking.Deficiency.Steps.Basic
public import SquarePacking.Finite.SevenDeletions.Projection
import Mathlib.Tactic.Linarith

/-! # Orienting the tiles at a corner

Order corner tiles by the difference of their two axis minima. The
projection tests below force a gap of one. After swapping the axes if
necessary the right tile misses the lower triangle. A single cut w
then describes the two contributions to an overlap.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase

open Finite.SevenDeletions.Projection

def corner (p : Point) := p.1 < 1 ∧ p.2 < 1
def near (q : UnitSquare) := ∃ z ∈ q.openTile, corner z
def rank (q : UnitSquare) := lower q (1, 0) - lower q (0, 1)

/-- Local support comparisons in geometry.py. -/
structure CornerTest : Prop where
  order : ∀ (q r : UnitSquare) (v : Point),
    0 < lower q (1, 0) → 0 < lower q (0, 1) →
    0 < lower r (1, 0) → 0 < lower r (0, 1) →
    near q → near r → (v.1 ≠ 0 ∨ v.2 ≠ 0) → upper q v ≤ lower r v →
    (rank q + 1 ≤ rank r ∨ rank r + 1 ≤ rank q) ∧
    (1 ≤ lower q (1, 1) ∨ 1 ≤ lower r (1, 1))
  center : ∀ q : UnitSquare, q.closedTile ⊆ box 2 2 → (1, 1) ∈ q.openTile

private theorem closed_room {q : UnitSquare} {k d : ℝ} (hd : 0 < d)
    (h : ∀ z ∈ q.openTile, room k d z) : q.closedTile ⊆ box k k := by
  rw [← q.closure_openTile]
  have sub : q.openTile ⊆ Icc d (k - d) ×ˢ Icc d (k - d) := by
    intro p hp
    obtain ⟨a, b, c, f⟩ := h p hp
    exact ⟨⟨a.le, b.le⟩, c.le, f.le⟩
  intro p hp
  obtain ⟨⟨a, b⟩, c, f⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) hp
  exact ⟨hd.trans_le a, by linarith, hd.trans_le c, by linarith⟩

theorem two (test : CornerTest) : packingDeficiency 2 = 3 := by
  obtain ⟨d, hd, m, q, hm, _, inside, sep, _⟩ := strict (k := 2) (by decide)
  have common (i) : ((1, 1) : Point) ∈ (q i).openTile :=
    test.center _ (by
      have h := closed_room (q := q i) (k := (↑(2 : ℕ) : ℝ)) hd (fun _ hp => inside i hp)
      simpa using h)
  have small : m ≤ 1 := by
    by_contra! h
    exact disjoint_left.mp (sep (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, h⟩ from
      fun he => by cases he)) (common _) (common _)
  have h : strictPackingNumber 2 ≤ m := by exact_mod_cast hm
  have one : 1 ≤ strictPackingNumber 2 := Nat.le_findGreatest
    (P := fun n => minimumSide n < (↑(2 : ℕ) : ℝ)) (by decide)
    (by simpa using (show minimumSide (1 ^ 2) < (↑(2 : ℕ) : ℝ) by rw [minimumSide_sq]; norm_num))
  unfold packingDeficiency
  omega

/-- All retained corner tiles lie above the diagonal and to the right
of w. Before deletion the other tile can also use the strip y > 1 - w. -/
def keep (w : ℝ) (p : Point) := w < p.1 ∧ 1 < p.1 + p.2

def clipped (k d w : ℝ) (p : Point) :=
  room k d p ∧ (corner p → keep w p)

def whole (k d w : ℝ) (p : Point) :=
  room k d p ∧ (corner p → keep w p ∨ 1 - w < p.2)

def Cut (k d n : ℝ) : Prop :=
  ∃ w : ℝ, Fit {p | clipped k d w p} (n - 1) ∧ Fit {p | whole k d w p} n

variable {m : ℕ} {q : Fin m → UnitSquare} {n : ℝ}

private theorem dropOne {U : Set Point} (hm : n ≤ m)
    (sep : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (bad : ∀ i j, ¬ (q i).openTile ⊆ U → ¬ (q j).openTile ⊆ U → i = j) :
    Fit U (n - 1) := by
  classical
  by_cases ex : ∃ i, ¬ (q i).openTile ⊆ U
  · obtain ⟨i, hi⟩ := ex
    let a := Finset.univ.erase i
    have eq : a.card + 1 = m := by
      simpa [a] using Finset.card_erase_add_one (Finset.mem_univ i)
    apply Fits.of_family (fun j : a => q j) _ (by simp)
    · intro j
      exact by_contra fun h => (Finset.mem_erase.mp j.property).1 (bad _ _ h hi)
    · intro j l z hj hl
      exact Subtype.ext (by_contra fun h => disjoint_left.mp (sep h) hj hl)
    · rw [Fintype.card_coe]
      have : (a.card : ℝ) + 1 = m := by exact_mod_cast eq
      linarith
  push Not at ex
  exact Fits.of_family q (by simp; linarith) (by simp) ex
    (fun _ _ _ hi hj => by_contra fun h => disjoint_left.mp (sep h) hi hj)

private theorem minima {p : Point} {t : UnitSquare} (hp : p ∈ t.openTile) :
    lower t (1, 0) ≤ p.1 ∧ lower t (0, 1) ≤ p.2 ∧ lower t (1, 1) < p.1 + p.2 := by
  have h := t.openTile_subset_closedTile hp
  obtain ⟨e, he, sub⟩ := Metric.isOpen_iff.mp t.isOpen_openTile p hp
  have shift : (p.1 - e / 2, p.2) ∈ t.openTile := by
    apply sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [coord] using (mem h (1, 0)).1
  · simpa [coord] using (mem h (0, 1)).1
  · have le := (mem (t.openTile_subset_closedTile shift) (1, 1)).1
    simp [coord] at le
    linarith

private theorem positive {t : UnitSquare} {k : ℝ} (h : t.closedTile ⊆ box k k) :
    0 < lower t (1, 0) ∧ 0 < lower t (0, 1) := by
  obtain ⟨x, hx, ex⟩ := (endpoints t (1, 0)).1.1
  obtain ⟨y, hy, ey⟩ := (endpoints t (0, 1)).1.1
  rw [← ex, ← ey]
  simpa [coord] using And.intro (h hx).1 (h hy).2.2.1

private def orient (swap : Bool) (p : Point) := if swap then p.swap else p

private theorem reorient {U : Set Point} (swap : Bool)
    (f : Fit {p | orient swap p ∈ U} n) : Fit U n := by
  cases swap
  · exact f
  · exact transpose f (fun _ h => h)

private theorem corner_swap (s : Bool) {p : Point} (h : corner (orient s p)) : corner p := by
  cases s
  · exact h
  · exact ⟨h.2, h.1⟩

private theorem room_swap (s : Bool) {k d : ℝ} {p : Point} (h : room k d p) :
    room k d (orient s p) := by
  cases s
  · exact h
  · exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private theorem orient_pair {u v : UnitSquare} (hu : 0 < lower u (1, 0) ∧ 0 < lower u (0, 1))
    (hv : 0 < lower v (1, 0) ∧ 0 < lower v (0, 1))
    (gap : rank u + 1 ≤ rank v ∨ rank v + 1 ≤ rank u) (safe : 1 ≤ lower u (1, 1)) :
    ∃ (s : Bool) (w : ℝ), (∀ p ∈ u.openTile, keep w (orient s p)) ∧
      (∀ p ∈ v.openTile, 1 - w < (orient s p).2) := by
  unfold rank at gap
  rcases gap with h | h
  · refine ⟨true, (lower u (0, 1) + 1 - lower v (1, 0)) / 2, ?_, ?_⟩
    · intro p hp
      have m := minima hp
      simp [keep, orient]
      constructor <;> linarith [hu.1, hv.2, m.2.1, m.2.2]
    · intro p hp
      simp [orient]
      linarith [hu.1, hv.2, (minima hp).1]
  · refine ⟨false, (lower u (1, 0) + 1 - lower v (0, 1)) / 2, ?_, ?_⟩
    · intro p hp
      have m := minima hp
      simp [keep, orient]
      constructor <;> linarith [hu.2, hv.1, m.1, m.2.2]
    · intro p hp
      simp [orient]
      linarith [hu.2, hv.1, (minima hp).2.1]

private theorem split_pair {k : ℕ} {d : ℝ} (hd : 0 < d) (hm : n ≤ m)
    (inside : ∀ i p, p ∈ (q i).openTile → room k d p)
    (sep : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {i j : Fin m} (all : ∀ l, near (q l) → l = i ∨ l = j)
    {s : Bool} {w : ℝ} (a : ∀ p ∈ (q i).openTile, keep w (orient s p))
    (b : ∀ p ∈ (q j).openTile, 1 - w < (orient s p).2) :
    Cut k d n ∧ Notched k (n - 1) := by
  have left (l) (ne : l ≠ j) {p : Point} (hp : p ∈ (q l).openTile)
      (h : corner (orient s p)) : keep w (orient s p) := by
    have e := (all l ⟨p, hp, corner_swap s h⟩).resolve_right ne
    exact a p (e ▸ hp)
  have right (l) (ne : l ≠ i) {p : Point} (hp : p ∈ (q l).openTile)
      (h : corner (orient s p)) : 1 - w < (orient s p).2 := by
    have e := (all l ⟨p, hp, corner_swap s h⟩).resolve_left ne
    exact b p (e ▸ hp)
  have drop : Fit {p | clipped k d w p} (n - 1) := by
    apply reorient s
    refine dropOne hm sep ?_
    have eq (l) (bad : ¬ (q l).openTile ⊆ {p | clipped k d w (orient s p)}) : l = j := by
      by_contra ne
      exact bad (fun p hp => ⟨room_swap s (inside l p hp), left l ne hp⟩)
    exact fun _ _ u v => (eq _ u).trans (eq _ v).symm
  refine ⟨⟨w, drop, ?_⟩, d, hd, ?_⟩
  · apply reorient s
    apply Fits.of_family q (by simpa using hm) (by simp) _
      (fun _ _ _ u v => by_contra fun h => disjoint_left.mp (sep h) u v)
    intro l p hp
    refine ⟨room_swap s (inside l p hp), fun hit => ?_⟩
    rcases all l ⟨p, hp, corner_swap s hit⟩ with rfl | rfl
    · exact .inl (a p hp)
    · exact .inr (b p hp)
  · rcases le_total (1 / 2) w with hw | hw
    · refine drop.mono (fun p hp => ⟨hp.1, ?_⟩) le_rfl
      unfold free
      by_contra! h
      linarith [(hp.2 ⟨by linarith [h.1], h.2⟩).1, h.1]
    · apply transpose (U := {p | room k d p ∧ (corner p → 1 - w < p.2)}) _ (by
        intro p hp
        refine ⟨room_swap true hp.1, ?_⟩
        change 1 / 2 ≤ p.2 ∨ 1 ≤ p.1
        by_contra! h
        linarith [hp.2 ⟨h.2, by linarith [h.1]⟩, h.1])
      apply reorient s
      refine dropOne hm sep ?_
      intro l r hl hr
      have il : l = i := by
        by_contra ne
        exact hl (fun p hp => ⟨room_swap s (inside l p hp), right l ne hp⟩)
      have ir : r = i := by
        by_contra ne
        exact hr (fun p hp => ⟨room_swap s (inside r p hp), right r ne hp⟩)
      exact il.trans ir.symm

theorem cut {k : ℕ} {d : ℝ} (test : CornerTest) (hd : 0 < d)
    (f : Fit {p | room k d p} n) : Cut k d n ∧ Notched k (n - 1) := by
  obtain ⟨m, q, hm, _, inside, sep, _⟩ := f
  have pos (i) := positive (closed_room (k := k) (q := q i) hd fun _ h => inside i h)
  have gap (i j) (ne : i ≠ j) (hi : near (q i)) (hj : near (q j)) :
      (rank (q i) + 1 ≤ rank (q j) ∨ rank (q j) + 1 ≤ rank (q i)) ∧
      (1 ≤ lower (q i) (1, 1) ∨ 1 ≤ lower (q j) (1, 1)) := by
    obtain ⟨v, hv, h⟩ := separate (sep ne)
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      rcases hv with (rfl | rfl) | h
      · simp
      · simp
      · exact .inl h.1
    rcases h with h | h
    · exact test.order _ _ _ (pos i).1 (pos i).2 (pos j).1 (pos j).2 hi hj nz h
    · obtain ⟨a, b⟩ := test.order _ _ _ (pos j).1 (pos j).2 (pos i).1 (pos i).2 hj hi nz h
      exact ⟨a.symm, b.symm⟩
  have bounds (i) (hi : near (q i)) : -1 < rank (q i) ∧ rank (q i) < 1 := by
    obtain ⟨p, hp, x, y⟩ := hi
    unfold rank
    constructor <;> linarith [(minima hp).1, (minima hp).2.1, (pos i).1, (pos i).2]
  by_cases ex : ∃ i j, i ≠ j ∧ near (q i) ∧ near (q j)
  · obtain ⟨i, j, ne, hi, hj⟩ := ex
    obtain ⟨ord, tri⟩ := gap i j ne hi hj
    have all (l) (hl : near (q l)) : l = i ∨ l = j := by
      by_contra! h
      have bi := bounds i hi
      have bj := bounds j hj
      have bl := bounds l hl
      rcases (gap l i h.1 hl hi).1 with a|a <;>
        rcases (gap l j h.2 hl hj).1 with b|b <;> rcases ord with c|c <;> linarith
    rcases tri with t|t
    · obtain ⟨_, _, a, b⟩ := orient_pair (pos i) (pos j) ord t
      exact split_pair hd hm (fun i _ h => inside i h) sep all a b
    · obtain ⟨_, _, a, b⟩ := orient_pair (pos j) (pos i) ord.symm t
      exact split_pair hd hm (fun i _ h => inside i h) sep (fun l h => (all l h).symm) a b
  have drop : Fit {p | room k d p ∧ ¬corner p} (n - 1) := by
    apply dropOne hm sep
    have hit (l) (bad : ¬ (q l).openTile ⊆ {p | room k d p ∧ ¬corner p}) : near (q l) :=
      by_contra fun h => bad (fun p hp => ⟨inside l hp, fun c => h ⟨p, hp, c⟩⟩)
    exact fun i j u v => by_contra fun ne => ex ⟨i, j, ne, hit i u, hit j v⟩
  refine ⟨⟨1, drop.mono (fun _ h => ⟨h.1, fun c => (h.2 c).elim⟩) le_rfl, ?_⟩,
    d, hd, drop.mono (fun p h => ⟨h.1, ?_⟩) le_rfl⟩
  · apply Fits.of_family q (by simpa using hm) (by simp) _
      (fun _ _ _ u v => by_contra fun h => disjoint_left.mp (sep h) u v)
    intro i p hp
    have r : room k d p := inside i hp
    exact ⟨r, fun _ => .inr (by linarith [r.2.2.1])⟩
  · unfold free
    by_contra! hn
    exact h.2 ⟨by linarith [hn.1], hn.2⟩

end SquarePacking.Deficiency.Steps
