module

public import SquarePacking.WastedSpace.SharpWaste.FirstTrigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Repartitioning a pair of material intervals

A neighboring pair has total width between 3U/2 and 9U/2. Relaunch
one, two or three equal intervals without moving the outer walls.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

variable {D : System} {t a b : ℝ}

def fresh (D : System) (t a b : ℝ) (ps : List Piece) : Prop :=
  chain a ps b ∧ (∀ p ∈ ps, live D t p) ∧ ∀ p ∈ ps, p.born = t

theorem grid {w : ℝ} (hw : w ∈ Icc D.U (2 * D.U)) (n : ℕ)
    (eq : width D t a b = n * w) : ∃ ps, fresh D t a b ps ∧ ps.length = n := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, zero_mul, width] at eq
    exact ⟨[], ⟨(D.wall t).injective (sub_eq_zero.mp eq).symm, by simp, by simp⟩, rfl⟩
  | succ n ih =>
    let m := (D.wall t).symm (D.wall t a + w)
    have mid : D.wall t m = D.wall t a + w := (D.wall t).apply_symm_apply _
    have wl : width D t a m ∈ Icc D.U (2 * D.U) := by
      rwa [width, mid, add_sub_cancel_left]
    have wr : width D t m b = n * w := by
      unfold width at *
      rw [Nat.cast_succ] at eq
      rw [mid]
      linarith
    obtain ⟨ps, ⟨cover, h, start⟩, size⟩ := ih wr
    exact ⟨⟨a, m, t⟩ :: ps, ⟨⟨rfl, cover⟩, List.forall_mem_cons.mpr ⟨launch t wl, h⟩,
      List.forall_mem_cons.mpr ⟨rfl, start⟩⟩, by simp [size]⟩

theorem pair_grid {p q : Piece} (hp : live D t p) (hq : live D t q)
    (join : p.right = q.left) :
    ∃ ps, fresh D t p.left q.right ps ∧ ps.length ≤ 3 := by
  let W := width D t p.left q.right
  have total : W = width D t p.left p.right + width D t q.left q.right := by
    unfold W width
    rw [join]
    ring
  obtain ⟨p₁, p₂⟩ := live_width hp
  obtain ⟨q₁, q₂⟩ := live_width hq
  obtain ⟨w, n, hw, eq, size⟩ : ∃ w : ℝ, ∃ n : ℕ,
      w ∈ Icc D.U (2 * D.U) ∧ W = n * w ∧ n ≤ 3 := by
    rcases le_total W (2 * D.U) with h | h
    · exact ⟨W, 1, ⟨by linarith [D.up], h⟩, by norm_num, by decide⟩
    rcases le_total W (4 * D.U) with k | k
    · exact ⟨W / 2, 2, ⟨by linarith, by linarith⟩, by norm_num; ring, by decide⟩
    exact ⟨W / 3, 3, ⟨by linarith [D.up], by linarith [D.up]⟩, by norm_num; ring, le_rfl⟩
  obtain ⟨ps, hf, len⟩ := grid hw n eq
  exact ⟨ps, hf, len.trans_le size⟩

theorem reserve_append (D : System) (xs ys : List Piece) :
    reserve D (xs ++ ys) = reserve D xs + reserve D ys := by simp [reserve]

theorem pair_spent {p q : Piece} (hp : live D t p) (hq : live D t q)
    (join : p.right = q.left) (ht : t ≤ D.finish)
    (event : D.cost p.left p.right p.born t = D.B ∨ D.cost q.left q.right q.born t = D.B)
    {ps : List Piece} (new : fresh D t p.left q.right ps) :
    D.B + reserve D ps ≤ reserve D [p, q] := by
  have spent : D.B ≤ D.cost p.left p.right p.born t + D.cost q.left q.right q.born t := by
    rcases event with e | e
    · exact e.ge.trans (le_add_of_nonneg_right (D.nn hq.1.le hq.2.1))
    exact e.ge.trans (le_add_of_nonneg_left (D.nn hp.1.le hp.2.1))
  have newCost := (reserve_chain new.1 ht new.2.1 new.2.2).2
  have split := D.space hp.1.le (join.trans_le hq.1.le) ht
  have ptime := D.time hp.1.le hp.2.1 ht
  have space : D.cost p.left p.right t D.finish + D.cost q.left q.right t D.finish =
      D.cost p.left q.right t D.finish := by
    rw [← join]
    exact split
  rw [newCost, ← space]
  simp only [reserve, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith only [spent, ptime, D.time hq.1.le hq.2.1 ht]

end Restart

end SquarePacking.WastedSpace.SharpWaste
