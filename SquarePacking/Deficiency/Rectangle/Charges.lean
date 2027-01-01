module

public import SquarePacking.Deficiency.Rectangle.Neighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local charges and width-independent budgets

The sum Z pays for the two local area charges, pitch losses from the
squared inclinations, slope errors and comparison with a neighbor.
The term proportional to the peak is kept separate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n : ℕ} {Q : Packing (Fin m) n n}

/-- One charge per physical column. The integral of the local waste is
used in place of a sum over overlapping enlarged rectangles. -/
def charge (D : Band Q) (K : ℝ) (j : ℕ) :=
  D.shortfall j + 2 * D.tiltError j + K * load Q D.l D.u j

structure Control (D : Band Q) (K H s T Z : ℝ) : Prop where
  positive : 0 < K
  height : 4 ≤ H
  width : D.u - D.l = 8 * H
  col : D.col = index Q
  margin : D.m = 3 * s
  size : D.B = 3 * s
  mag : ∀ j < n, |D.b j| = D.τ j
  holes : holeArea Q (Icc D.l D.u) ≤ s
  scale : s ≤ Z
  total : D.total ≤ T
  energy : D.energy ≤ Z
  variation : D.variation ≤ Z
  weighted : (∑ j ∈ Finset.range n, mass D j * D.τ j) ≤ Z
  budget : (∑ j ∈ Finset.range n, charge D K j) ≤ Z
  adjacent : ∀ j < n, (D.tiles j).Nonempty → ∀ r < n, j ≤ r + 1 → r ≤ j + 1 →
    D.τ r ≤ D.τ j + K * load Q D.l D.u j

private theorem charge_sum (D : Band Q) {K : ℝ} (pk : 0 < K) :
    (∑ j ∈ Finset.range n, charge D K j) ≤
      2 * holeArea Q (Icc D.l D.u) + (∑ j ∈ Finset.range n, mass D j * D.τ j) +
        2 * (D.variation + D.energy) + K * density Q D.l D.u := by
  unfold charge
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    D.tilt_sum]
  refine add_le_add (add_le_add ?_ le_rfl) (mul_le_mul_of_nonneg_left (load_sum ..) pk.le)
  change (∑ j ∈ Finset.range n, (2 * area Q (j + 1 / 2) D.l D.u + squares D j)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (area_sum ..) zero_le_two)
    (Finset.sum_le_sum fun _ h => squares_le D (Finset.mem_range.mp h))

/-- The constants are chosen before the width, the height and the strip. -/
theorem controlled_columns :
    ∃ G ≥ (1 : ℝ), ∀ {m n : ℕ} {Q : Packing (Fin m) n n} {y H s e : ℝ},
      4 ≤ H → 0 < e → H * e ≤ s → 48 * s ≤ 1 → StripFlow.Estimates Q y H s e →
      ∃ (D : Band Q) (K : ℝ), D.l = y - 4 * H ∧ D.u = y + 4 * H ∧
        Control D K H s (G * (Q.waste + s)) (G * s) := by
  obtain ⟨A, pa, vertical⟩ := vertical_comparison
  obtain ⟨K, pk, adj⟩ := neighbor_comparison pa
  obtain ⟨J, pj, paths⟩ := path_bounds
  let G := 200 + 80 * A + K + 2 * J
  have large : 1 ≤ G := by unfold G; linarith
  refine ⟨G, large, ?_⟩
  intro m n Q y H s e ph pe he tiny est
  have nh : 0 < H := by linarith
  have ns := (mul_pos nh pe).le.trans he
  have al := est.sections.aligned est.bottom est.top ns (by linarith)
  have lines := vertical Q cap_pos cap_range (y - 4 * H) (y + 4 * H)
  have low : 3 * s ≤ cap / 2 := by unfold cap; linarith
  obtain ⟨b, peak⟩ := peaks Q (y - 4 * H) (y + 4 * H) (index Q)
  let D := al.band lines low peak pa
  have width : D.u - D.l = 8 * H := by change y + 4 * H - (y - 4 * H) = _; ring
  obtain ⟨Y, cy, fit, tr⟩ := est.trace
  let f := fun x => |signedField Q.pinwheelCompletion cap (x, Y x)|
  have hd := Q.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cf : Continuous f :=
    ((contDiff_signedField _ hd cap_pos).continuous.comp (continuous_id'.prodMk cy)).abs
  have cmp (j) (hj : j < n) (x) (hx : x ∈ half j) :
      D.τ j ≤ f x + A * lineCost Q D.l D.u x := by
    change |b j| ≤ _
    rcases peak.witness j with ⟨eq, _⟩ | ⟨i, hi, eq⟩
    · rw [eq, abs_zero]
      exact add_nonneg (abs_nonneg _) (mul_nonneg pa.le (lineCost_nn ..))
    rw [eq, add_comm]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans
      (al.compare lines low hj hi hx (fit x (half_subset hj hx))))
  have den : density Q D.l D.u ≤ s := est.density
  have holes : holeArea Q (Icc D.l D.u) ≤ s := est.holes
  obtain ⟨total, weighted⟩ := trace_moments D ph width rfl rfl pa den cf
    (fun _ => abs_nonneg _) cmp
  have nw := Q.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have travel : D.total ≤ G * (Q.waste + s) := by
    have first : (∫ x in Icc (0 : ℝ) n, f x) ≤ J * Q.waste := (paths Q).2 Y cy _ _
    linarith only [total, first, mul_le_mul_of_nonneg_right
      (show 2 * J ≤ G by unfold G; linarith) nw, mul_le_mul_of_nonneg_right
      (show 2 * A ≤ G by unfold G; linarith) ns]
  have mix : (∑ j ∈ Finset.range n, mass D j * D.τ j) ≤ (108 + 12 * A) * s := by
    change (∫ x in Icc (0 : ℝ) n, f x ^ 2) ≤ 2 * e at tr
    linarith only [weighted, mul_le_mul_of_nonneg_left tr nh.le, he,
      mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) (mul_nonneg pa.le ns)]
  have eng : D.energy ≤ (4 + 12 * A) * s := by
    have h : D.energy ≤ 2 * (∫ x in Icc (0 : ℝ) n, traceEnergy Q cap Y x) +
        4 * (3 * s) * A * density Q D.l D.u :=
      al.energy lines low peak pa fit (trace_integrable Q cap_pos cy)
    linarith only [h, tr, mul_le_mul_of_nonneg_right ph pe.le, he, ns,
      mul_le_mul_of_nonneg_left (den.trans (show s ≤ 1 by linarith)) (mul_nonneg pa.le ns)]
  have osc : D.variation ≤ (4 + 16 * A) * s := by
    have h : D.variation ≤ 4 * A * density Q D.l D.u + D.energy :=
      al.variation_bound lines low peak pa
    linarith only [h, eng, mul_le_mul_of_nonneg_left den pa.le]
  have bud := charge_sum D pk
  refine ⟨D, K, rfl, rfl, pk, ph, width, rfl, rfl, rfl, fun _ _ => rfl, holes,
    le_mul_of_one_le_left ns large, travel, eng.trans ?_, osc.trans ?_, mix.trans ?_, ?_,
    adj al lines low peak⟩
  · exact mul_le_mul_of_nonneg_right (by unfold G; linarith) ns
  · exact mul_le_mul_of_nonneg_right (by unfold G; linarith) ns
  · exact mul_le_mul_of_nonneg_right (by unfold G; linarith) ns
  unfold G
  linarith only [bud, holes, mix, osc, eng, mul_le_mul_of_nonneg_left den pk.le, ns,
    mul_nonneg pj.le ns, mul_nonneg pa.le ns]

end Columns

end SquarePacking.Deficiency.Rectangle
