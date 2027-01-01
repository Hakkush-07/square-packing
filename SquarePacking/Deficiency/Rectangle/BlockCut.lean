module

public import SquarePacking.Deficiency.Rectangle.RelativeRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single cut for a retained block

Only the selected strip has to fit in the shortened rectangle. Padding
the rest of the board supplies the integer exterior for the analytic
estimates without imposing any shortening there. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Ordered

namespace Wide

structure Fit (h : ℕ) (s e T Z A d v q t p : ℝ) : Prop where
  nd : 0 < d
  sd : d ≤ 1 / 200
  pv : 0 < v
  pa : 0 < A
  pq : 0 < q
  pp : 0 < p
  nt : 0 ≤ t
  tp : t ≤ p * v
  ht : 1 / (h : ℝ) * (9 * s) ≤ A * v
  absorb : 6 * (1 / (h : ℝ) ^ 2 * (9 * s)) ≤ d * t
  small : A * v ≤ d
  energy : 108 * Z / h ≤ q * v
  tiny : q * v ≤ d
  charge : Z ≤ d
  scale : 360 * s ≤ d
  pitch : A * v * pitchBudget s T Z ≤ d
  clip : t * (54 * T) ≤ d * v
  residual : relativeBudget h e T Z ≤ d
  trim : trimBudget h s e Z ≤ d * v

variable {m n k a h : ℕ} {Q : Packing (Fin m) n n}
  {s e T Z A d v q t p : ℝ} (b : WideBlock Q k a h s e T Z)

abbrev win := tent h b.ph
abbrev arc := b.L.arc (win b)

include b in
theorem short_on_strip {l : ℕ} {P : Packing (Fin l) n k}
    (ext : SquareExtension P Q) (comp : P.StrictlyCompressed) :
    ShortOn Q (stripTiles Q a h) := by
  have pk : 0 < k := lt_of_lt_of_le (Nat.add_pos_right a b.ph) b.inside
  refine ⟨(P.one_le_waste_of_strictlyCompressed pk comp).trans_eq ext.waste.symm, ?_⟩
  obtain ⟨x, px, xn, sub⟩ := comp
  refine ⟨x, px, xn, ?_⟩
  intro i hi z hz
  refine ⟨?_, (Q.contained i hz).2⟩
  rcases ext.tiles i with ⟨j, eq⟩ | ⟨_, out⟩
  · rw [eq] at hz
    exact (sub j hz).1
  exact ((out _ (Q.tile i).center_mem_openTile).not_ge
    ((Finset.mem_filter.mp hi).2.2.trans b.buffer)).elim

theorem nn (i) (hi : i < n) : 0 ≤ b.r i :=
  (b.L.err_nn (win b) hi).trans (b.relative.error i hi)

variable (u : Fit h s e T Z A d v q t p)
include u

theorem errors : (∑ i ∈ Finset.range n, b.L.err (win b) i) ≤ d :=
  (Finset.sum_le_sum fun i hi => b.relative.error i (Finset.mem_range.mp hi)).trans
    (b.relative.budget.trans u.residual)

theorem arcs : Arcs (arc b) n b.r A d v q := by
  refine ⟨u.nd.le, by linarith [u.sd], u.pv, u.pa.le, u.pq.le, u.small,
    ?_, nn b, b.relative.budget.trans u.residual, ?_, ?_, u.tiny⟩
  · intro j hj
    apply (b.L.max_tilt (win b) (tent_height h b.ph) hj).trans
    rw [b.size]; exact u.ht
  · intro j hj
    exact (b.relative.travel j hj).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right u.scale (abs_nonneg _)))
  rw [energy, Nat.Ico_zero_eq_range]
  exact b.weights.tilt_energy.trans u.energy

theorem cut_cost :
    holeArea Q (rows a h) + 3 * (h + 4) * (∑ i ∈ Finset.Ico 0 n,
      (b.D.τ i ^ 2 + 2 * b.L.err (win b) i)) ≤ h / 8 := by
  rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hh : 4 ≤ (h : ℝ) := b.control.height
  have z := b.bounds.angles.trans (u.charge.trans u.sd)
  have small := (errors b u).trans u.sd
  have ht := b.holes.trans (b.control.scale.trans (u.charge.trans u.sd))
  linarith only [hh, ht, mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ (h : ℝ) + 4),
    mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ (h : ℝ) + 4)]

theorem split (peak : ∃ i < n, p * v ≤ |(arc b (i + 1)).coeff t|) :
    ∃ j ≤ n, unitPeriod.real (missed (arc b) (Finset.Ico 0 j)) ≤ (2 * factor A q p + 3) * d ∧
      unitPeriod.real (missed (arc b) (Finset.Ico j n)) ≤ (2 * factor A q p + 3) * d := by
  have g := arcs b u
  obtain ⟨zero, last⟩ := b.L.zero (win b)
  apply g.split zero last u.pp peak
  · have ht := tent_height h b.ph
    apply (price b.L (win b) ht u.nt u.nd.le (by linarith [u.sd])
      (by rw [b.size]; exact u.absorb)).trans
    have bound := mul_le_mul ((show 1 / (h : ℝ) * b.L.B ≤ A * v by rw [b.size]; exact u.ht))
      (errors b u) (Finset.sum_nonneg fun _ hi => b.L.err_nn (win b) (Finset.mem_range.mp hi))
      (mul_nonneg u.pa.le u.pv.le)
    have tr : (b.L.scan (win b) ht).trimming ≤ d * v := b.trim.trans u.trim
    unfold arc
    linarith only [bound, tr]
  apply g.gain_bound u.nt
  exact (mul_le_mul_of_nonneg_left b.tilt_sum u.nt).trans u.clip

end Wide

end SquarePacking.Deficiency.Rectangle
