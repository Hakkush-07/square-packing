module

public import SquarePacking.Finite.SixDeletions.Trapezoids
public import SquarePacking.Finite.SixDeletions.Views
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the two local tests to nonnegative slopes

First choose the quarter turn with positive horizontal component at
least the absolute vertical component. A corner allows transposition.
A wall allows reflection in the middle of its three periods.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Replay

open Layout

def Pose.reduced (r : Pose) : Prop := 0 < r.c ∧ 0 ≤ r.s ∧ r.s ≤ r.c

private def spin (q : UnitSquare) : UnitSquare := {q with angle := q.angle + Real.pi / 2}

private theorem spin_cos (q : UnitSquare) : (read (spin q)).c = -(read q).s := by
  simp [spin, read, Real.cos_add]

private theorem spin_sin (q : UnitSquare) : (read (spin q)).s = (read q).c := by
  simp [spin, read, Real.sin_add]

private theorem spin_tile (q : UnitSquare) : (spin q).closedTile = q.closedTile :=
  q.closedTile_add_quarter_turn

theorem orient (q : UnitSquare) :
    ∃ r : UnitSquare, r.center = q.center ∧ r.closedTile = q.closedTile ∧
      0 < (read r).c ∧ |(read r).s| ≤ (read r).c := by
  obtain ⟨p, center, same, dom⟩ : ∃ p : UnitSquare, p.center = q.center ∧
      p.closedTile = q.closedTile ∧ |(read p).s| ≤ |(read p).c| := by
    rcases le_total |(read q).s| |(read q).c| with h | h
    · exact ⟨q, rfl, rfl, h⟩
    exact ⟨spin q, rfl, spin_tile q, by rw [spin_sin, spin_cos, abs_neg]; exact h⟩
  have nz : (read p).c ≠ 0 := by
    intro hz
    have hz' : (read p).s = 0 := by simpa [hz] using dom
    have h : (read p).s ^ 2 + (read p).c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    norm_num [hz, hz'] at h
  rcases nz.lt_or_gt with h | h
  · refine ⟨spin (spin p), center, by rw [spin_tile, spin_tile, same], ?_⟩
    rw [spin_sin, spin_cos, spin_cos, spin_sin, abs_neg]
    exact ⟨neg_pos.mpr h, by simpa [abs_of_neg h] using dom⟩
  exact ⟨p, center, same, h, by simpa [abs_of_pos h] using dom⟩

private theorem reverse_tail (f g : ℕ → ℝ) (n : ℕ)
    (left : ∀ i < 60, f i = 0 ∧ g i = 0)
    (right : ∀ i, 60 ≤ i → i < 60 + n → f i = g (60 + n - 1 - (i - 60))) :
    ∑ i ∈ Finset.range (60 + n), f i = ∑ i ∈ Finset.range (60 + n), g i := by
  rw [Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => (left i (Finset.mem_range.mp hi)).1.trans
      (left i (Finset.mem_range.mp hi)).2.symm
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [right (60 + i) (by omega) (by omega)]
  congr 1
  omega

variable {D : Data}

private theorem reflect_wall (h : D.Checked) (q : UnitSquare) :
    D.refs.wall.real (turn q 15 15 true false).closedTile = D.refs.wall.real q.closedTile := by
  have hs := q.isClosed_closedTile.measurableSet
  have ht : MeasurableSet (Layout.flip q.closedTile) := measurable_swap hs
  rw [D.wall_real (turn q 15 15 true false).isClosed_closedTile.measurableSet,
    D.wall_real hs, turn_tile, patch_real hs]
  congr 2
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range.mp hp
    refine reverse_tail _ _ 30 (fun i hi => by simp [Data.along, hi.not_ge]) ?_
    intro j hj hj'
    have e := fraction_view (a := 15) (b := 15) (p := p) (j := j) hs true false
      (by omega) (by omega)
    norm_num [reverseIndex] at e
    rw [e, show 60 + 30 - 1 - (j - 60) = 149 - j by omega]
    simp only [Data.along, Data.H, ite_eq_left (show 60 ≤ j ∧ j < 90 by omega),
      ite_eq_left (show 60 ≤ 149 - j ∧ 149 - j < 90 by omega), ite_eq_left hp']
    rw [show (149 - j) % 10 = 9 - j % 10 by omega, h.interval p hp' _ (Nat.mod_lt _ (by decide))]
  · refine reverse_tail _ _ 31 (fun i hi => by simp [Data.across, hi.not_ge]) ?_
    intro p hp hp'
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have e := fraction_view (a := 15) (b := 15) (p := p) (j := j) ht false true
      (by omega) (by omega)
    norm_num [reverseIndex] at e
    rw [show 60 + 31 - 1 - (p - 60) = 150 - p by omega]
    simp only [Data.across, Data.V, ite_eq_left hp, ite_eq_left (show 60 ≤ 150 - p by omega),
      ite_eq_left hj']
    rw [show (150 - p) % 10 = (10 - p % 10) % 10 by omega,
      h.line j hj' _ (Nat.mod_lt _ (by decide))]
    exact congrArg (fun x => _ * x) e

theorem reduce_corner (D : Data) {q : UnitSquare} (fit : q.closedTile ⊆ rect 15 15)
    (center : q.center ∈ Icc 0.5 6.8 ×ˢ Icc 0.5 6.8) :
    ∃ r : UnitSquare, (read r).reduced ∧ r.closedTile ⊆ rect 15 15 ∧
      r.center ∈ Icc 0.5 6.8 ×ˢ Icc 0.5 6.8 ∧
      D.refs.corner.real r.closedTile = D.refs.corner.real q.closedTile := by
  obtain ⟨p, ce, eq, hc, hs⟩ := orient q
  rw [← ce] at center
  rw [← eq] at fit ⊢
  rcases le_total 0 (read p).s with u | u
  · exact ⟨p, ⟨hc, u, (abs_le.mp hs).2⟩, fit, center, rfl⟩
  refine ⟨transpose p, ?_, ?_, ⟨center.2, center.1⟩, ?_⟩
  · simpa [Pose.reduced, transpose, read, Real.cos_neg, Real.sin_neg] using
      And.intro hc (And.intro (neg_nonneg.mpr u) ((neg_le.mpr (abs_le.mp hs).1)))
  · rw [transpose_tile]
    exact fun _ hz => ⟨(fit hz).2, (fit hz).1⟩
  rw [D.corner_real (transpose p).isClosed_closedTile.measurableSet,
    D.corner_real p.isClosed_closedTile.measurableSet, transpose_tile, Layout.flip_flip,
    patch_transpose, add_comm (score _ _ _ (Layout.flip _))]

theorem reduce_wall (h : D.Checked) {q : UnitSquare} (fit : WallPose q) (top : q.center.2 ≤ 6.5)
    (deep : ∃ z ∈ q.closedTile, z.2 < 5.8 - 1 / 40) :
    ∃ r : UnitSquare, (read r).reduced ∧ r.closedTile ⊆ rect 15 15 ∧
      r.center ∈ Icc 7 8 ×ˢ Icc 0.5 6.5 ∧ (∃ z ∈ r.closedTile, z.2 < 5.8 - 1 / 40) ∧
      D.refs.wall.real r.closedTile = D.refs.wall.real q.closedTile := by
  obtain ⟨p, ce, eq, hc, hs⟩ := orient q
  obtain ⟨sub, hx, hy⟩ := fit
  rw [← ce] at hx hy top
  rw [← eq] at sub deep ⊢
  rcases le_total 0 (read p).s with u | u
  · exact ⟨p, ⟨hc, u, (abs_le.mp hs).2⟩, sub, ⟨hx, hy.1, top⟩, deep, rfl⟩
  refine ⟨turn p 15 15 true false, ?_, ?_, ?_, ?_, reflect_wall h p⟩
  · simpa [Pose.reduced, turn, read, Real.cos_neg, Real.sin_neg] using
      And.intro hc (And.intro (neg_nonneg.mpr u) (neg_le.mpr (abs_le.mp hs).1))
  · rw [turn_tile]
    intro z hz
    have m := sub hz
    change (15 - z.1 ∈ Icc (0 : ℝ) 15) ∧ z.2 ∈ Icc 0 15 at m
    exact ⟨⟨by linarith [m.1.2], by linarith [m.1.1]⟩, m.2⟩
  · exact ⟨show 15 - p.center.1 ∈ Icc (7 : ℝ) 8 from
      ⟨by linarith [hx.2], by linarith [hx.1]⟩, hy.1, top⟩
  · rw [turn_tile]
    obtain ⟨z, hz, lower⟩ := deep
    refine ⟨(15 - z.1, z.2), ?_, lower⟩
    change (15 - (15 - z.1), z.2) ∈ p.closedTile
    simpa using hz

end Replay

end SquarePacking.Finite.SixDeletions
