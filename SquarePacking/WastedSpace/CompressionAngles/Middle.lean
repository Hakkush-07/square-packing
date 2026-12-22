module

public import SquarePacking.WastedSpace.CompressionAngles.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A simultaneous packing of the aligned middle rows -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace Cut

variable {e : End} (g : Cut e)

def span (j : ℕ) := g.F - (j + 1) * g.u - (e.cut (e.active j).card - j * e.p)

def strip (j : ℕ) : Set Point :=
  {z | (j : ℝ) < z.1 ∧ z.1 < j + 1 ∧
    e.cut (e.active j).card < z.2 + e.p * z.1 ∧ z.2 + g.u * z.1 < g.F}

def rows := {z | ∃ j < g.N, z ∈ g.strip j}

def middle : ℝ := ∑ j ∈ Finset.range g.N, (⌊g.span j⌋₊ : ℝ)

theorem span_nn (j : ℕ) (hj : j < g.N) : 0 ≤ g.span j := by
  have xy := (e.cut_mono (show (e.active j).card + 1 ≤ e.I from g.early j hj)).trans g.lo
  have dl : 1 ≤ e.d := by linarith [e.cd, mul_le_of_le_one_left e.dp.le e.cl.le]
  unfold span
  unfold End.cut at xy ⊢
  push_cast at xy
  linarith [mul_le_mul_of_nonneg_left g.le (Nat.cast_nonneg j), g.small]

theorem middle_fit : Fits {0} g.rows g.middle := by
  refine fit_sum g.N g.strip _ ?_ (fun j hj _ hz => ⟨j, hj, hz⟩) ?_
  · intro j hj
    have grid := Fits.grid (A := {0}) (by simp) 1 ⌊g.span j⌋₊
    rw [Nat.cast_one, one_mul] at grid
    apply grid.move j (e.cut (e.active j).card - j * e.p)
    rintro z ⟨x, x', y, y'⟩
    simp only [strip, mem_ofPred_eq]
    have bound := y'.trans_le (Nat.floor_le (g.span_nn j hj))
    unfold span at bound
    exact ⟨by linarith, by linarith, by linarith [mul_pos x e.pp],
      by linarith [mul_lt_mul_of_pos_right x' g.pos]⟩
  · intro i _ j _ ij z a b
    have cij : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
    exact (not_lt.mpr cij) (b.1.trans a.2.1)

private theorem sum_span (a t : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a + t * i)) = a * n + t * n * (n - 1 : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem row_count :
    (g.F - e.cut 0 - g.u) * g.N + (e.p - g.u) * g.N * (g.N - 1 : ℝ) / 2 -
      (∑ j ∈ Finset.range g.N, ((e.active j).card : ℝ)) * e.d -
      g.N * (e.d - 1) - e.J 0 ≤ g.middle := by
  let miss (j : ℕ) : ℝ := if j < e.J 0 then 1 else 0
  have bound (j : ℕ) (hj : j ∈ Finset.range g.N) :
      g.F - e.cut 0 - g.u + (e.p - g.u) * j -
      (e.active j).card * e.d - (e.d - 1) - miss j ≤ (⌊g.span j⌋₊ : ℝ) := by
    have eq : g.span j = g.F - e.cut 0 - g.u + (e.p - g.u) * j -
        (e.active j).card * e.d := by unfold span End.cut; push_cast; ring
    rw [← eq]
    unfold miss
    split
    · linarith [Nat.lt_floor_add_one (g.span j), e.cd, mul_le_of_le_one_left e.dp.le e.cl.le]
    · rename_i h
      have a : Int.fract (g.span j) ≤ e.d - 1 :=
        g.rounding j (Finset.mem_range.mp hj) (not_lt.mp h)
      rw [natCast_floor_eq_intCast_floor (g.span_nn j (Finset.mem_range.mp hj))]
      unfold Int.fract at a
      linarith
  have b : (∑ j ∈ Finset.range g.N, miss j) ≤ e.J 0 := by
    unfold miss
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    exact (Finset.card_le_card (t := Finset.range (e.J 0)) (fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)).trans_eq (Finset.card_range _)
  have h := Finset.sum_le_sum bound
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_span,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at h
  exact (sub_le_sub_left b _).trans h

end Cut

end SquarePacking.WastedSpace.CompressionAngles
