module

public import SquarePacking.WastedSpace.CompressionAngles.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling the two gaps in each row of an end staircase -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace End

variable (e : End)

def active (j : ℕ) := (Finset.range e.I).filter fun i => e.J i ≤ j

theorem active_prefix {i j : ℕ} (hi : i < e.I) (hj : e.J i ≤ j) :
    i + 1 ≤ (e.active j).card := by
  rw [← Finset.card_range (i + 1)]
  apply Finset.card_le_card
  intro l hl
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.trans_lt hi), (e.mono h).trans hj⟩

def row (j : ℕ) : Set Point :=
  {z | z ∈ e.f.trapezoid e.w e.h ∧ (j : ℝ) < z.1 ∧ z.1 < j + 1 ∧
    (z.2 + e.p * z.1 < e.cut 0 ∨ e.cut (e.active j).card < z.2 + e.p * z.1)}

/-- A horizontal interval of any nonnegative real length loses at most one
tile to rounding. The short coordinate in the band is the second one. -/
private theorem cells {A : Set ℝ} (ang : 0 ∈ A) (j : ℕ) {l r : ℝ} (le : l ≤ r) :
    Fits A {z | (j : ℝ) < z.1 ∧ z.1 < j + 1 ∧ l < z.2 ∧ z.2 < r} (r - l - 1) := by
  apply Fits.lower ((Fits.grid ang 1 ⌊r - l⌋₊).move (j : ℝ) l ?_)
  · push_cast
    linarith [Nat.lt_floor_add_one (r - l)]
  · rintro z ⟨a, b, c, d⟩
    simp only [mem_ofPred_eq]
    norm_num at b
    exact ⟨by linarith, by linarith, by linarith, by linarith [Nat.floor_le (sub_nonneg.mpr le)]⟩

theorem row_fit {A : Set ℝ} (ang : 0 ∈ A) (j : ℕ) (hj : j < e.W) :
    Fits A (e.row j) (e.h - (e.active j).card * e.d - e.p - 2) := by
  let l := e.cut 0 - (j + 1) * e.p
  let r := e.cut (e.active j).card - j * e.p
  have le : (j : ℝ) + 1 ≤ e.m := by exact_mod_cast Nat.le_trans hj e.tall
  have lo : 0 ≤ l := by
    unfold l cut
    push_cast
    linarith [mul_le_mul_of_nonneg_right le e.pp.le, e.Dn]
  have hl : l ≤ r := by
    unfold l r
    linarith [e.cut_mono (Nat.zero_le (e.active j).card), e.pp]
  have hi : r ≤ e.h := by
    have z : (e.active j).card ≤ e.I :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range e.I)
    have t : e.cut e.I ≤ e.h := e.room
    unfold r
    linarith [e.cut_mono z, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) e.pp.le]
  have sub {z : Point} (a : (j : ℝ) < z.1) (b : z.1 < j + 1)
      (c : 0 < z.2) (d : z.2 < e.h) : z ∈ e.f.trapezoid e.w e.h := by
    have jw : (j : ℝ) + 1 ≤ e.W := by exact_mod_cast hj
    refine ⟨(Nat.cast_nonneg j).trans_lt a, ?_, c, d⟩
    unfold Frame.X
    linarith [e.base, mul_pos e.f.ht c]
  apply Fits.lower (Fits.add (cells ang j lo) (cells ang j hi) ?_ ?_ ?_)
  · unfold l r cut; push_cast; linarith
  · rintro z ⟨a, b, c, d⟩
    refine ⟨sub a b c (d.trans_le (hl.trans hi)), a, b, Or.inl ?_⟩
    unfold l at d
    linarith [mul_lt_mul_of_pos_right b e.pp]
  · rintro z ⟨a, b, c, d⟩
    refine ⟨sub a b ((lo.trans hl).trans_lt c) d, a, b, Or.inr ?_⟩
    unfold r at c
    linarith [mul_lt_mul_of_pos_right a e.pp]
  · exact fun _ a b => (not_lt.mpr hl) (b.2.2.1.trans a.2.2.2)

/-- All the tilted columns and the upright rows in one end. The active
prefix in each row separates the two upright intervals from every column. -/
theorem pack {A : Set ℝ} (zero : 0 ∈ A) (ang : e.α ∈ A) :
    Fits A (e.f.trapezoid e.w e.h)
      ((∑ i ∈ Finset.range e.I, ((e.m : ℝ) - e.J i)) +
       ∑ j ∈ Finset.range e.W, (e.h - (e.active j).card * e.d - e.p - 2)) := by
  let S := {z | ∃ i < e.I, z ∈ e.slab i}
  let T := {z | ∃ j < e.W, z ∈ e.row j}
  have cols : Fits A S (∑ i ∈ Finset.range e.I, ((e.m : ℝ) - e.J i)) := by
    refine fit_sum e.I e.slab _ (e.column ang) (fun i hi _ hz => ⟨i, hi, hz⟩) ?_
    intro i _ j _ ij z a b
    exact (not_lt.mpr (e.cut_mono (show i + 1 ≤ j from ij))) (b.2.2.1.trans a.2.2.2)
  have rows : Fits A T (∑ j ∈ Finset.range e.W,
      (e.h - (e.active j).card * e.d - e.p - 2)) := by
    refine fit_sum e.W e.row _ (e.row_fit zero) (fun j hj _ hz => ⟨j, hj, hz⟩) ?_
    intro i _ j _ ij z a b
    have le : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
    exact (not_lt.mpr le) (b.2.1.trans a.2.2.1)
  refine cols.add rows ?_ ?_ ?_
  · rintro z ⟨i, _, hz⟩
    exact hz.1
  · rintro z ⟨j, _, hz⟩
    exact hz.1
  · rintro z ⟨i, hi, _, jz, left, right⟩ ⟨j, _, _, _, upper, h | h⟩
    · exact (not_lt.mpr (e.cut_mono (Nat.zero_le i))) (left.trans h)
    · have hj : e.J i ≤ j := by
        by_contra! hn
        have jle : (j : ℝ) + 1 ≤ e.J i := by exact_mod_cast hn
        linarith
      exact (not_lt.mpr (e.cut_mono (e.active_prefix hi hj))) (h.trans right)

end End

end SquarePacking.WastedSpace.CompressionAngles
