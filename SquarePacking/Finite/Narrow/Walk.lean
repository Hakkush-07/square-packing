module

public import SquarePacking.Finite.Narrow.Basic
import SquarePacking.Finite.TileBounds
import SquarePacking.Geometry.ContactChain
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! # From arbitrary packings to a sequence of separating slopes -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real Finset Finite.SevenDeletions Finite.SevenDeletions.Projection

/-- The k+1 slopes separate k+2 tiles. The two wall normals have slope zero. -/
def total (k : ℕ) (W : ℝ) (m θ : ℕ → ℝ) :=
  cost W 0 (m 0) (θ 0) +
    (∑ i ∈ range k, cost W (m i) (m (i + 1)) (θ (i + 1))) +
    cost W (m k) 0 (θ (k + 1))

private theorem slope {q r : UnitSquare} {W H : ℝ}
    (narrow : W < 2) (hq : q.closedTile ⊆ rect W H) (hr : r.closedTile ⊆ rect W H)
    (hd : Disjoint q.openTile r.openTile) (hy : q.center.2 ≤ r.center.2) :
    ∃ m : ℝ, upper q (m, 1) ≤ lower r (m, 1) := by
  obtain ⟨v, hv, sep⟩ := separate hd
  have ne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    rcases hv with (rfl | rfl) | h
    · exact .inl one_ne_zero
    · exact .inr one_ne_zero
    · exact .inl h.1
  have normal : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ p ∈ q.closedTile, ∀ t ∈ r.closedTile, coord (a, b) p ≤ coord (a, b) t := by
    rcases sep with h | h
    · exact ⟨v.1, v.2, ne, fun _ hp _ ht => (Projection.mem hp v).2.trans
        (h.trans (Projection.mem ht v).1)⟩
    refine ⟨-v.1, -v.2, by simpa using ne, fun p hp t ht => ?_⟩
    have e := (Projection.mem ht v).2.trans (h.trans (Projection.mem hp v).1)
    simp only [coord] at e ⊢
    linarith
  obtain ⟨a, b, nz, order⟩ := normal
  obtain ⟨⟨ql, qu⟩, _⟩ := Finite.center_range hq
  obtain ⟨⟨rl, ru⟩, _⟩ := Finite.center_range hr
  have edge (s : UnitSquare) (e : ℝ) (he : e ^ 2 = 1 / 4) :
      (s.center.1 + e, s.center.2) ∈ s.closedTile :=
    Finite.mem_of_sq_le (by simp [he])
  have pos : 0 < b := by
    by_contra! hb
    have y := mul_le_mul_of_nonpos_right hy hb
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have h := order _ (edge q (-(1 / 2)) (by norm_num)) _ (edge r (1 / 2) (by norm_num))
      simp only [coord] at h
      linarith [mul_neg_of_pos_of_neg (show 0 < r.center.1 + 1 - q.center.1 by linarith) ha]
    · have neg := lt_of_le_of_ne hb (nz.resolve_left (not_not.mpr ha))
      have dist := Finite.center_separation hd
      have eq : q.center.2 = r.center.2 := by
        have h := order _ (q.openTile_subset_closedTile q.center_mem_openTile)
          _ (r.openTile_subset_closedTile r.center_mem_openTile)
        simp only [coord, ha, mul_zero, zero_add] at h
        exact hy.antisymm (by
          by_contra! bad
          exact h.not_gt (mul_lt_mul_of_neg_right bad neg))
      rw [eq] at dist
      nlinarith [mul_pos (show 0 < q.center.1 + 1 - r.center.1 by linarith)
        (show 0 < r.center.1 + 1 - q.center.1 by linarith)]
    · have h := order _ (edge q (1 / 2) (by norm_num)) _ (edge r (-(1 / 2)) (by norm_num))
      simp only [coord] at h
      linarith [mul_pos (show 0 < q.center.1 + 1 - r.center.1 by linarith) ha]
  refine ⟨a / b, ?_⟩
  obtain ⟨p, hp, ep⟩ := (endpoints q (a / b, 1)).2.1
  obtain ⟨t, ht, et⟩ := (endpoints r (a / b, 1)).1.1
  rw [← ep, ← et]
  apply le_of_mul_le_mul_right _ pos
  simpa only [coord, add_mul, mul_one, mul_assoc, div_mul_cancel₀ _ pos.ne'] using order p hp t ht

private theorem axes {q : UnitSquare} {W H : ℝ} (h : q.closedTile ⊆ rect W H) :
    0 ≤ lower q (1, 0) ∧ upper q (1, 0) ≤ W ∧
    0 ≤ lower q (0, 1) ∧ upper q (0, 1) ≤ H := by
  obtain ⟨p, hp, ep⟩ := (endpoints q (1, 0)).1.1
  obtain ⟨t, ht, et⟩ := (endpoints q (1, 0)).2.1
  obtain ⟨r, hr, er⟩ := (endpoints q (0, 1)).1.1
  obtain ⟨s, hs, es⟩ := (endpoints q (0, 1)).2.1
  rw [← ep, ← et, ← er, ← es]
  simpa [coord] using And.intro (h hp).1.1 ⟨(h ht).1.2, (h hr).2.1, (h hs).2.2⟩

private def cut (W m : ℝ) (q : UnitSquare) := lower q (m, 1) - m * (W / 2)

private theorem pay {q : UnitSquare} {W H : ℝ} (h : q.closedTile ⊆ rect W H) (a b : ℝ) :
    cut W a q + cost W a b q.angle ≤ upper q (b, 1) - b * (W / 2) := by
  obtain ⟨l, r, _⟩ := axes h
  simp only [cut, cost, upper, lower, coord, mul_one, mul_zero, add_zero] at l r ⊢
  rcases le_total a b with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linarith only [mul_nonneg l (sub_nonneg.mpr e)]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr e)]

/-- Sorting by centre height gives an actual sequence of separating lines.
The sum of the n tile costs telescopes between the two end walls. -/
theorem walk {k : ℕ} {W H : ℝ} (P : Packing (Fin (k + 2)) W H) (narrow : W < 2) :
    ∃ m θ : ℕ → ℝ, total k W m θ ≤ H := by
  let y := fun i => (P.tile i).center.2
  let e := Tuple.sort y
  let q (j : ℕ) := P.tile (e ⟨min j (k + 1), by omega⟩)
  have inside (j : ℕ) : (q j).closedTile ⊆ rect W H := P.contained _
  have adj (i : ℕ) : ∃ a : ℝ, i ≤ k → upper (q i) (a, 1) ≤ lower (q (i + 1)) (a, 1) := by
    by_cases h : i ≤ k
    · have sep : Disjoint (q i).openTile (q (i + 1)).openTile := by
        apply P.disjoint
        exact e.injective.ne (fun eq => by have := congrArg Fin.val eq; simp at this; omega)
      have ord : (q i).center.2 ≤ (q (i + 1)).center.2 :=
        Tuple.monotone_sort y (show (⟨min i (k + 1), by omega⟩ : Fin (k + 2)) ≤
          ⟨min (i + 1) (k + 1), by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      obtain ⟨m, hm⟩ := slope narrow (inside i) (inside (i + 1)) sep ord
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun bad => (h bad).elim⟩
  choose m hm using adj
  let θ i := (q i).angle
  have bound (j : ℕ) (hj : j ≤ k) :
      cost W 0 (m 0) (θ 0) +
        ∑ i ∈ range j, cost W (m i) (m (i + 1)) (θ (i + 1)) ≤ cut W (m j) (q (j + 1)) := by
    induction j with
    | zero =>
      simp only [range_zero, sum_empty, add_zero, θ]
      have h := pay (inside 0) 0 (m 0)
      unfold cut at *
      linarith only [h, (axes (inside 0)).2.2.1, hm 0 hj]
    | succ i ih =>
      rw [sum_range_succ, ← add_assoc]
      exact (add_le_add_left (ih (by omega)) _).trans
        ((pay (inside (i + 1)) _ _).trans (sub_le_sub (hm (i + 1) hj) le_rfl))
  refine ⟨m, θ, ?_⟩
  unfold total
  have last := pay (inside (k + 1)) (m k) 0
  have first := bound k le_rfl
  dsimp only [θ] at first ⊢
  linarith only [first, last, (axes (inside (k + 1))).2.2.2]

end SquarePacking.Narrow
