module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameColumns
public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All geometric costs on the same sample -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι}
    {a b l u t h ε j k x y v : ℝ} {B : Set Point}

theorem hole_bound {α : Type*} [MeasureSpace α] {S : Set α}
    (ne : 0 ≤ ε) (size : volume S ≤ ENNReal.ofReal ε) : (volume S).toReal ≤ ε :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top size).trans_eq (ENNReal.toReal_ofReal ne)

theorem TestColumn.loss (c : TestColumn q H a b l u ε B j k x) (ne : 0 ≤ ε) :
    columnLoss q l u x ≤ 8 * ε := by
  unfold columnLoss
  apply (mul_le_mul_of_nonneg_left (hole_bound ne c.holes) (by positivity :
    0 ≤ 2 * Real.pi)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) ne

theorem RowPair.edge (r : RowPair q H a b l u t h ε B j k)
    (left : TestColumn q H a b l u ε B j k x)
    (right : TestColumn q H a b l u ε B j k y) (ne : 0 ≤ ε) :
    edgeLength q x y j k ≤ 4 * ε := by
  have m := Icc_subset_Icc left.inside.1 right.inside.2
  have n := Icc_subset_Icc r.bottom.inside.1 r.top.inside.2
  have cost {s u v w : ℝ} {line : ℝ → Point}
      (sub : Icc s u ⊆ Icc v w) (c : volume (edgeHoles q line v w) ≤ ENNReal.ofReal ε) :
      (volume (edgeHoles q line s u)).toReal ≤ ε :=
    hole_bound ne ((measure_mono (sdiff_subset_sdiff_left sub)).trans c)
  unfold edgeLength
  exact (add_le_add (add_le_add (add_le_add (cost m r.bottom.holes)
    (cost m r.top.holes)) (cost n left.holes)) (cost n right.holes)).trans_eq (by ring)

/-- All inner rectangles use the same height pair. Their costs do
not depend on the width or on the total number of tiles. -/
theorem FrameBudget.price [Fintype ι] (f : FrameBudget q H a b l u t h ε B)
    (r : RowPair q H a b l u t h ε B j k)
    (left : TestColumn q H a b l u ε B j k x)
    (right : TestColumn q H a b l u ε B j k y)
    (frame : CleanFrame q H x y j k) (nv : 0 ≤ v) (angle : v * h ≤ 2) :
    frameCost q H v x y j k ≤ 32896 * ε := by
  have cost := r.substrip left.inside right.inside
  have pe := f.tol
  have ph := f.step
  have pt := f.pos
  have paid : ENNReal.ofReal 20 * volume (paddedHoles q x y j k) ≤
      ENNReal.ofReal t * ENNReal.ofReal (ε * h) := by
    apply le_trans (mul_le_mul_of_nonneg_left cost (by positivity))
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul pt.le]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have bottom : volume (edgeHoles q (fun z => (z, j)) x y) ≤ ENNReal.ofReal ε :=
    (measure_mono (sdiff_subset_sdiff_left
      (Icc_subset_Icc left.inside.1 right.inside.2))).trans r.bottom.holes
  have low := frame.low_error f.rule pt pe.le (by linarith [f.period]) r.length angle nv paid bottom
  let Q := Icc x y ×ˢ Icc j k
  have sub : (volume (frameHoles q Q)).toReal ≤ ε := by
    apply hole_bound pe.le
    apply ((measure_mono frame_inside).trans cost).trans
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_right f.scale pe.le]
  have box : (volume (frameHoles q Q)).toReal +
      64 * v ^ 2 * (lowTiles q H Q).card ≤ 513 * ε := by
    rw [mul_assoc]
    exact (add_le_add sub (mul_le_mul_of_nonneg_left low
      (by norm_num : (0 : ℝ) ≤ 64))).trans_eq (by ring)
  have edge := r.edge left right pe.le
  have p : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  have s : (2 * Real.pi) ^ 2 ≤ 64 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  exact (add_le_add
    ((mul_le_mul_of_nonneg_left edge (by positivity : 0 ≤ 4 * Real.pi)).trans
      (mul_le_mul_of_nonneg_right p (by positivity)))
    ((mul_le_mul_of_nonneg_left box (sq_nonneg (2 * Real.pi))).trans
      (mul_le_mul_of_nonneg_right s (by positivity)))).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
