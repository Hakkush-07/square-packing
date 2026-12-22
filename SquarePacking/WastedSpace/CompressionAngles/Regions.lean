module

public import SquarePacking.WastedSpace.CompressionAngles.Middle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of all five regions in a staircase end -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace End

def cols (e : End) := {z | ∃ i < e.I, z ∈ e.slab i}

def number (e : End) := ∑ i ∈ Finset.range e.I, ((e.m : ℝ) - e.J i)

theorem cols_fit (e : End) : Fits {e.α} e.cols e.number := by
  refine fit_sum e.I e.slab _ (e.column (by simp)) (fun i hi _ hz => ⟨i, hi, hz⟩) ?_
  intro i _ j _ ij z a b
  exact (not_lt.mpr (e.cut_mono (show i + 1 ≤ j from ij))) (b.2.2.1.trans a.2.2.2)

theorem rect_sub (e : End) : box e.W e.h ⊆ e.f.trapezoid e.w e.h := by
  rintro z ⟨x, u, y, v⟩
  refine ⟨x, ?_, y, v⟩
  unfold Frame.X
  linarith [e.base, mul_pos e.f.ht y]

theorem cut_first (e : End) {x : ℝ} (h : x < e.W) : e.p * x < e.cut 0 := by
  have hm : (e.W : ℝ) ≤ e.m := by exact_mod_cast e.tall
  unfold cut
  push_cast
  linarith [e.Dn, mul_lt_mul_of_pos_left (h.trans_le hm) e.pp]

end End

namespace Cut

variable {e : End} (g : Cut e)

def left (e : End) : Set Point :=
  {z | 0 < z.1 ∧ z.1 < e.W ∧ 0 < z.2 ∧ z.2 + e.p * z.1 < e.cut 0}

def lower : Set Point :=
  {z | 0 < z.1 ∧ z.1 < g.N ∧ g.F < z.2 + g.u * z.1 ∧ z.2 < e.h}

def upper : Set Point :=
  {z | g.N < z.1 ∧ z.1 < e.W ∧ e.cut e.I < z.2 + e.p * z.1 ∧ z.2 < e.h}

def walls := left e ∪ (g.lower ∪ g.upper)

theorem far {z : Point} (hz : z ∈ g.lower ∪ g.upper) :
    0 < z.1 ∧ z.1 < e.W ∧ e.cut e.I < z.2 + e.p * z.1 ∧ z.2 < e.h := by
  rcases hz with ⟨x, u, a, b⟩ | ⟨x, u, a, b⟩
  · exact ⟨x, u.trans_le (Nat.cast_le.mpr g.nle),
      g.lo.trans_lt (a.trans_le (add_le_add_right
        (mul_le_mul_of_nonneg_right g.le x.le) _)), b⟩
  · exact ⟨(Nat.cast_nonneg _).trans_lt x, u, a, b⟩

theorem split_walls (z : Point) (l : z ∈ left e) (r : z ∈ g.lower ∪ g.upper) : False :=
  (not_lt.mpr (e.cut_mono (Nat.zero_le e.I))) ((g.far r).2.2.1.trans l.2.2.2)

theorem walls_sub : g.walls ⊆ e.f.trapezoid e.w e.h := by
  intro z hz
  apply e.rect_sub
  have le := e.cut_mono (Nat.zero_le e.I)
  rcases hz with ⟨x, u, y, v⟩ | r
  · exact ⟨x, u, y, by linarith [g.lo, g.fits, mul_pos e.pp x]⟩
  · obtain ⟨x, u, y, v⟩ := g.far r
    exact ⟨x, u, by linarith [e.cut_first u], v⟩

theorem rows_sub : g.rows ⊆ e.f.trapezoid e.w e.h := by
  rintro z ⟨j, hj, x, u, y, v⟩
  have xn := (Nat.cast_nonneg _).trans_lt x
  have le : z.1 < e.W := u.trans_le (by exact_mod_cast Nat.le_trans hj g.nle)
  apply e.rect_sub
  exact ⟨xn, le, by linarith [e.cut_first le, e.cut_mono (Nat.zero_le (e.active j).card)],
    by linarith [g.fits, mul_pos g.pos xn]⟩

theorem rows_walls (z : Point) (a : z ∈ g.rows) (b : z ∈ g.walls) : False := by
  obtain ⟨j, hj, x, u, l, r⟩ := a
  rcases b with h | h | h
  · exact (not_lt.mpr (e.cut_mono (Nat.zero_le _))) (l.trans h.2.2.2)
  · exact (not_lt.mpr h.2.2.1.le) r
  · have jn : (j : ℝ) + 1 ≤ g.N := by exact_mod_cast hj
    exact (not_lt.mpr jn) (h.1.trans u)

theorem no_cols (z : Point) (a : z ∈ e.cols) (b : z ∈ g.rows ∪ g.walls) : False := by
  obtain ⟨i, hi, _, jz, l, r⟩ := a
  rcases b with ⟨j, _, _, u, y, _⟩ | h | h
  · have hj : e.J i ≤ j := by
      by_contra! hn
      have jle : (j : ℝ) + 1 ≤ e.J i := by exact_mod_cast hn
      linarith
    exact (not_lt.mpr (e.cut_mono (e.active_prefix hi hj))) (y.trans r)
  · exact (not_lt.mpr (e.cut_mono (Nat.zero_le _))) (l.trans h.2.2.2)
  · exact (not_lt.mpr (e.cut_mono (show i + 1 ≤ e.I from hi))) ((g.far h).2.2.1.trans r)

end Cut

end SquarePacking.WastedSpace.CompressionAngles
