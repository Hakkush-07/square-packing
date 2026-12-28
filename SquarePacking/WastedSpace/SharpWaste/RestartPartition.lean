module

public import SquarePacking.WastedSpace.SharpWaste.Relaunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite schedules of adjacent-pair restarts

Only a pair of neighbors changes at an event. The rest of the
partition keeps its original launch times, even at simultaneous
triggers. The reserve drops by at least the trigger cost.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

structure Event where
  time : ℝ
  first : Piece
  second : Piece
  replacements : List Piece

def Event.ends (e : Event) := e.first :: e.second :: e.replacements

/-- A complete schedule ends at the horizon. Every piece remains live
until its next event or the horizon, including the moment it stops. -/
inductive Schedule (D : System) : ℝ → List Piece → List Event → Prop
  | done {s ps} (le : s ≤ D.finish) (last : ∀ p ∈ ps, live D D.finish p) :
      Schedule D s ps []
  | step {s t xs ys p q ns es}
      (time : t ∈ Ico s D.finish)
      (ok : ∀ w ∈ xs ++ p :: q :: ys, live D t w)
      (join : p.right = q.left)
      (trigger : D.cost p.left p.right p.born t = D.B ∨ D.cost q.left q.right q.born t = D.B)
      (made : fresh D t p.left q.right ns) (few : ns.length ≤ 3)
      (rest : Schedule D t (xs ++ ns ++ ys) es) :
      Schedule D s (xs ++ p :: q :: ys) (⟨t, p, q, ns⟩ :: es)

variable {D : System} {a b s t : ℝ} {xs ys ns ps : List Piece} {p q : Piece}

theorem replace_pair (cover : chain a (xs ++ p :: q :: ys) b)
    (new : chain p.left ns q.right) : chain a (xs ++ ns ++ ys) b := by
  obtain ⟨m, left, right⟩ := (chain_append ..).mp cover
  simp only [chain] at right
  rw [List.append_assoc, chain_append]
  exact ⟨m, left, (chain_append ..).mpr ⟨q.right, right.1.symm ▸ new, right.2.2⟩⟩

theorem pair_adjacent (cover : chain a (xs ++ p :: q :: ys) b) : p.right = q.left := by
  obtain ⟨_, _, right⟩ := (chain_append ..).mp cover
  exact right.2.1

theorem drop_reserve (ok : ∀ w ∈ xs ++ p :: q :: ys, live D t w)
    (join : p.right = q.left) (ht : t ≤ D.finish)
    (event : D.cost p.left p.right p.born t = D.B ∨ D.cost q.left q.right q.born t = D.B)
    (made : fresh D t p.left q.right ns) :
    D.B + reserve D (xs ++ ns ++ ys) ≤ reserve D (xs ++ p :: q :: ys) := by
  have h := pair_spent (ok p (by simp)) (ok q (by simp)) join ht event made
  rw [show p :: q :: ys = [p, q] ++ ys from rfl]
  simp only [reserve_append]
  linarith only [h]

theorem schedule_exists (st : s ≤ D.finish) (cover : chain a ps b)
    (alive : ∀ p ∈ ps, live D s p)
    (wide : ∀ t ∈ Icc s D.finish, 3 * D.U ≤ width D t a b) :
    ∃ es, Schedule D s ps es := by
  obtain ⟨n, bound⟩ := exists_nat_gt (reserve D ps / D.B)
  have room := (div_lt_iff₀ D.bp).mp bound
  clear bound
  induction n generalizing s ps with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at room
    exact (room.not_ge (reserve_nonneg st alive)).elim
  | succ n ih =>
    rcases first_trigger st alive with last | ⟨t, ht, ok, hit⟩
    · exact ⟨[], .done st last⟩
    obtain ⟨xs, ys, p, q, rfl, event⟩ := trigger_pair cover ok (wide t ⟨ht.1, ht.2.le⟩) hit
    have join := pair_adjacent cover
    obtain ⟨ns, made, few⟩ := pair_grid (ok p (by simp)) (ok q (by simp)) join
    have drop := drop_reserve ok join ht.2.le event made
    have new : ∀ w ∈ xs ++ ns ++ ys, live D t w := by
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (h | h) | h
      · exact ok w (List.mem_append_left _ h)
      · exact made.2.1 w h
      exact ok w (by simp [h])
    obtain ⟨es, next⟩ := ih ht.2.le (replace_pair cover made.1) new
      (fun u hu => wide u ⟨ht.1.trans hu.1, hu.2⟩)
      (by rw [Nat.cast_succ] at room; linarith only [room, drop])
    exact ⟨_, .step ht ok join event made few next⟩

theorem Schedule.account {es : List Event} (run : Schedule D s ps es) :
    es.length * D.B ≤ reserve D ps ∧ ∀ e ∈ es, e.ends.length ≤ 5 := by
  induction run with
  | done le last =>
    simpa using reserve_nonneg (le_refl D.finish) last
  | step ht ok join event made few _ ih =>
    have drop := drop_reserve ok join ht.2.le event made
    rw [List.length_cons, Nat.cast_succ]
    exact ⟨by linarith only [drop, ih.1], List.forall_mem_cons.mpr
      ⟨by simp only [Event.ends, List.length_cons]; omega, ih.2⟩⟩

/-- The initial partition has exactly n intervals of width U. -/
theorem partition_exists (D : System) (st : s ≤ D.finish) (n : ℕ)
    (init : width D s a b = n * D.U)
    (wide : ∀ t ∈ Icc s D.finish, 3 * D.U ≤ width D t a b) :
    ∃ ps es, fresh D s a b ps ∧ ps.length = n ∧ Schedule D s ps es ∧
      es.length * D.B ≤ D.cost a b s D.finish ∧ ∀ e ∈ es, e.ends.length ≤ 5 := by
  obtain ⟨ps, h, len⟩ := grid (D := D) ⟨le_rfl, by linarith [D.up]⟩ n init
  obtain ⟨es, run⟩ := schedule_exists st h.1 h.2.1 wide
  exact ⟨ps, es, h, len, run, run.account.1.trans_eq
    (reserve_chain h.1 st h.2.1 h.2.2).2, run.account.2⟩

end Restart

end SquarePacking.WastedSpace.SharpWaste
