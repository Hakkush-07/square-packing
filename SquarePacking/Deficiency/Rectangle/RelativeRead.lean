module

public import SquarePacking.Deficiency.Rectangle.ArcGain
public import SquarePacking.Deficiency.StripCover
import SquarePacking.Deficiency.StripCover.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative errors in both transfers

Use the actual travel as the auxiliary tilt when covering the period.
Keep the cell margin on the left until the resulting sample is compared
with the integral of the test over one period. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Ordered

namespace Wide

variable {n : ℕ} {c : ℕ → Arc} {r : ℕ → ℝ} {A d v q B K : ℝ} {f : ℝ → ℝ}

theorem Arcs.read (g : Arcs c n r A d v q) {I : Finset ℕ} (sub : I ⊆ Finset.range n)
    {w : ℝ} (miss : unitPeriod.real (missed c I) ≤ w) (test : Test f B K) :
    (∫ z in (0 : ℝ)..1, f z) ≤ (1 + d) * sample c I f + B * (w + d) + 5 * K * d := by
  let b (i : ℕ) : Arc := { c i with tilt := (c i).travel }
  have tr : travelError b n = 0 := by simp [travelError, b]
  have cover := test.cover (a := b) (n := n) (s := I) (by rwa [Nat.Ico_zero_eq_range]) miss
  rw [tr, add_zero] at cover
  have eng : energy b n ≤ 10 * d := by
    have le (i) (hi : i ∈ Finset.range n) : (b (i + 1)).tilt ^ 2 ≤
        2 * r i + 8 * (c (i + 1)).tilt ^ 2 := by
      have lt := Finset.mem_range.mp hi
      have h := pow_le_pow_left₀ (abs_nonneg _) (g.length lt) 2
      rw [sq_abs] at h
      change (c (i + 1)).travel ^ 2 ≤ _
      linarith only [h, sq_nonneg (r i - 2 * |(c (i + 1)).tilt|),
        sq_abs (c (i + 1)).tilt,
        mul_le_mul_of_nonneg_left ((g.individual lt).trans g.sd) (g.nn i lt)]
    rw [energy, Nat.Ico_zero_eq_range]
    apply (Finset.sum_le_sum le).trans
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have sq := g.squares.trans g.tiny
    rw [energy, Nat.Ico_zero_eq_range] at sq
    linarith only [sq, g.sum]
  have point (i) (hi : i ∈ I) : |(b (i + 1)).tilt| * f (b (i + 1)).start ≤
      (1 + d) * (|(c (i + 1)).tilt| * f (c (i + 1)).start) + B * r i := by
    have lt := Finset.mem_range.mp (sub hi)
    have h := (abs_sub_abs_le_abs_sub ..).trans (g.travel i lt)
    unfold b
    dsimp
    linarith only [mul_le_mul_of_nonneg_right h (test.nonneg (c (i + 1)).start),
      mul_le_mul_of_nonneg_right (test.bounded (c (i + 1)).start) (g.nn i lt)]
  have cmp := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at cmp
  have small := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i h _ => g.nn i (Finset.mem_range.mp h))).trans g.sum
  unfold sample at *
  linarith only [cover, cmp, mul_le_mul_of_nonneg_left small test.bound_nonneg,
    mul_le_mul_of_nonneg_left eng test.slope_nonneg]

private theorem cells {l u : ℕ} {m : ℝ} {b e : ℕ → ℝ} {F : ℝ → ℝ}
    (lu : l ≤ u) (uk : u ≤ n) (nm : 0 ≤ m) (sm : m ≤ 1 / 2)
    (ne : ∀ j < n, 0 ≤ e j) (nf : ∀ x, 0 ≤ F x) (hi : ∀ s t : ℝ, IntegrableOn F (Icc s t))
    (est : ∀ j < n, ∀ x ∈ core j m, b j ≤ e j + F x) :
    (1 - 2 * m) * (∑ j ∈ Finset.Ico l u, b j) ≤
      (∑ j ∈ Finset.range n, e j) + ∫ x in (l : ℝ)..u, F x := by
  have whole (j : ℕ) (_ : j ∈ Ico l u) :
      IntervalIntegrable F volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by push_cast; linarith)]
    exact hi _ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := Nat.cast) lu whole,
    Finset.mul_sum]
  have sub : Finset.Ico l u ⊆ Finset.range n := fun i h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le uk)
  apply le_trans _ (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := e) (fun j hj _ => ne j (Finset.mem_range.mp hj))) le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have jk := Finset.mem_range.mp (sub hj)
  push_cast
  linarith only [cell_integral nm sm (ne j jk) nf (hi _ _) (est j jk)]

variable {m k a h : ℕ} {Q : Packing (Fin m) n n} {col : Fin m → ℕ}
  {τ e : ℕ → ℝ} {x y δ ν : ℝ}

theorem transfer (al : Alignment Q c a h col τ e r x)
    {D : ℝ → ℝ} (row : RowBound Q y d D) (hy : y ∈ rows a h) (inside : a + h ≤ n)
    (nm : 0 ≤ x) (sm : x ≤ 1 / 2) (pd : 0 < δ) (sd : δ ≤ Real.pi / 8)
    (nv : 0 ≤ ν) (vd : ν ≤ δ) (cap : ∀ j < n, |(c (j + 1)).tilt| ≤ ν)
    (nr : ∀ j < n, 0 ≤ τ j + r j) {l u : ℕ} (lu : l ≤ u) (uk : u ≤ n)
    (test : Test f B K) :
    (1 - 2 * x) * sample c (Finset.Ico l u) f ≤
      (∑ j ∈ Finset.range n, cellError c τ e r B K j) + B * d + rowTest Q δ ν y f l u := by
  let F := fun t => lowTilt Q δ ν y t * f (rowLift Q y t)
  have ni := test.bound_nonneg
  have nk := test.slope_nonneg
  have ne (j) (hj : j < n) : 0 ≤ cellError c τ e r B K j :=
    add_nonneg (mul_nonneg ni (al.nonneg j hj)) (mul_nonneg (by positivity) (nr j hj))
  have nn (t) : 0 ≤ F t + B * D t :=
    add_nonneg (mul_nonneg (le_min (norm_nonneg _) nv) (test.nonneg _))
      (mul_nonneg ni (row.nonneg _))
  have fi (s t) : IntegrableOn F (Icc s t) := test_integrable Q pd sd test ν y s t
  have it (s t) : IntegrableOn (fun x => F x + B * D x) (Icc s t) :=
    (fi s t).add (row.integrable.const_mul B).integrableOn
  have paid := cells lu uk nm sm ne nn it (fun j hj _ hx =>
    al.pointwise row hy inside nm pd sd nv vd hj (cap j hj) (nr j hj) test hx)
  have le : (l : ℝ) ≤ u := by exact_mod_cast lu
  rw [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc,
    integral_add (fi _ _) (row.integrable.const_mul B).integrableOn, integral_const_mul] at paid
  have cost := mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral (s := Icc (l : ℝ) u) row.integrable
      (ae_of_all _ row.nonneg)).trans row.cost) ni
  rw [rowTest, intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc]
  rw [add_assoc, add_comm (B * d)]
  exact paid.trans (add_le_add le_rfl (add_le_add le_rfl cost))

end Wide

end SquarePacking.Deficiency.Rectangle
