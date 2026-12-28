module

public import SquarePacking.WastedSpace.SharpWaste.WindowSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First trigger of a finite live partition

Shorten the horizon to a trigger of the first interval before
checking the rest. No assumption of distinct trigger times is used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

variable {D : System} {p : Piece} {s t : ℝ}

theorem live_between (h : live D t p) (hs : s ∈ Icc p.born t) : live D s p :=
  ⟨h.1, hs.1, h.2.2.1, (le_add_of_nonneg_right (D.nn h.1.le hs.2)).trans
    ((D.time h.1.le hs.1 hs.2).trans_le h.2.2.2)⟩

theorem first_trigger {ps : List Piece} (hst : s ≤ t)
    (alive : ∀ p ∈ ps, live D s p) :
    (∀ p ∈ ps, live D t p) ∨
    ∃ u ∈ Ico s t, (∀ p ∈ ps, live D u p) ∧
      ∃ p ∈ ps, D.cost p.left p.right p.born u = D.B := by
  induction ps generalizing t with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
    have hp := alive p (by simp)
    have tail : ∀ q ∈ ps, live D s q := fun q h => alive q (List.mem_cons_of_mem _ h)
    obtain ⟨u, hu, lu, last⟩ : ∃ u ∈ Icc s t, live D u p ∧
        (u = t ∨ D.cost p.left p.right p.born u = D.B) := by
      rcases le_or_gt (D.cost p.left p.right p.born t) D.B with le | hi
      · exact ⟨t, right_mem_Icc.mpr hst, ⟨hp.1, hp.2.1.trans hst, hp.2.2.1, le⟩, .inl rfl⟩
      obtain ⟨u, hu, eq⟩ := intermediate_value_Icc hst (D.cont hp.1.le p.born).continuousOn
        (show D.B ∈ Icc _ _ from ⟨hp.2.2.2, hi.le⟩)
      exact ⟨u, hu, ⟨hp.1, hp.2.1.trans hu.1, hp.2.2.1, eq.le⟩, .inr eq⟩
    rcases ih hu.1 tail with ok | ⟨v, hv, ok, q, hq, trigger⟩
    · have full : ∀ q ∈ p :: ps, live D u q := List.forall_mem_cons.mpr ⟨lu, ok⟩
      rcases hu.2.eq_or_lt with rfl | lt
      · exact .inl full
      exact .inr ⟨u, ⟨hu.1, lt⟩, full, p, by simp, last.resolve_left lt.ne⟩
    · exact .inr ⟨v, ⟨hv.1, hv.2.trans_le hu.2⟩, List.forall_mem_cons.mpr
        ⟨live_between lu ⟨hp.2.1.trans hv.1, hv.2.le⟩, ok⟩,
        q, List.mem_cons_of_mem _ hq, trigger⟩

private theorem split_last (p : Piece) (ps : List Piece) :
    ∃ xs q, p :: ps = xs ++ [q] := by
  induction ps generalizing p with
  | nil => exact ⟨[], p, rfl⟩
  | cons q qs ih =>
    obtain ⟨xs, r, h⟩ := ih q
    exact ⟨p :: xs, r, by rw [h, List.cons_append]⟩

/-- The triggering interval is paired with its successor if possible.
At the right wall it is paired with its predecessor. -/
theorem trigger_pair {a b : ℝ} {ps : List Piece} (cover : chain a ps b)
    (alive : ∀ p ∈ ps, live D t p) (wide : 3 * D.U ≤ width D t a b)
    (hit : ∃ p ∈ ps, D.cost p.left p.right p.born t = D.B) :
    ∃ xs ys p q, ps = xs ++ p :: q :: ys ∧
      (D.cost p.left p.right p.born t = D.B ∨ D.cost q.left q.right q.born t = D.B) := by
  obtain ⟨p, hp, event⟩ := hit
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hp
  cases ys with
  | cons q qs => exact ⟨xs, qs, p, q, rfl, .inl event⟩
  | nil =>
    cases xs with
    | nil =>
      simp only [List.nil_append, chain] at cover
      rw [cover.1, ← cover.2] at wide
      linarith [(live_width (alive p hp)).2, D.up]
    | cons q qs =>
      obtain ⟨zs, r, eq⟩ := split_last q qs
      exact ⟨zs, [], r, p, by rw [eq, List.append_assoc]; rfl, .inr event⟩

end Restart

end SquarePacking.WastedSpace.SharpWaste
