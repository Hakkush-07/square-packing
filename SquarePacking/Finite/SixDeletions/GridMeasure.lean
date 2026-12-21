module

public import SquarePacking.Finite.SixDeletions.Layout
public import SquarePacking.Finite.SixDeletions.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From tenth-grid segment weights to Borel measures

Parametrize each segment by the unit interval. The stored entry is its
whole mass. A tile receives that mass times the fraction hit, including
the full segment when a side of the tile coincides with it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

open scoped NNReal

def point (p j : ℕ) (t : ℝ) : Point := ((j + t) / 10, p / 10)

def part (S : Set Point) (p j : ℕ) : Set ℝ :=
  Icc 0 1 ∩ point p j ⁻¹' S

def fraction (S : Set Point) (p j : ℕ) : ℝ := volume.real (part S p j)

theorem fraction_nonneg (S : Set Point) (p j : ℕ) : 0 ≤ fraction S p j := measureReal_nonneg

theorem fraction_le (S : Set Point) (p j : ℕ) : fraction S p j ≤ 1 := by
  have h : volume.real (part S p j) ≤ volume.real (Icc (0 : ℝ) 1) :=
    measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne
  simpa [fraction, Real.volume_real_Icc] using h

theorem exists_hit {S : Set Point} {p j : ℕ} (h : fraction S p j ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, point p j t ∈ S := by
  by_contra! hn
  have he : part S p j = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => hn t ht.1 ht.2
  simp [fraction, he] at h

theorem fraction_board {a b p j : ℕ} (hp : p < 10 * b + 1) (hj : j < 10 * a) :
    fraction (rect a b) p j = 1 := by
  have hp' : (p : ℝ) ≤ 10 * b := by exact_mod_cast (show p ≤ 10 * b by omega)
  have hj' : (j : ℝ) + 1 ≤ 10 * a := by exact_mod_cast (show j + 1 ≤ 10 * a by omega)
  have sub : Icc (0 : ℝ) 1 ⊆ point p j ⁻¹' rect a b := by
    intro t ht
    simp only [point, mem_preimage, rect, mem_prod, mem_Icc]
    constructor <;> constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) p,
      Nat.cast_nonneg (α := ℝ) j]
  simp [fraction, part, inter_eq_left.mpr sub, Real.volume_real_Icc]

def segment (p j : ℕ) : Measure Point :=
  (volume.restrict (Icc (0 : ℝ) 1)).map (point p j)

instance (p j : ℕ) : IsFiniteMeasure (segment p j) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  unfold segment
  infer_instance

theorem segment_real {S : Set Point} (hs : MeasurableSet S) (p j : ℕ) :
    (segment p j).real S = fraction S p j := by
  have hm : Measurable (point p j) := by unfold point; fun_prop
  rw [segment, measureReal_def, Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    inter_comm]
  rfl

def layer (P J : ℕ) (A : Grid) : Measure Point :=
  ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range J, (A p j : ℝ≥0) • segment p j

instance (P J : ℕ) (A : Grid) : IsFiniteMeasure (layer P J A) := by
  unfold layer
  infer_instance

def score (P J : ℕ) (A : Grid) (S : Set Point) : ℝ :=
  ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range J, (A p j : ℝ) * fraction S p j

private theorem sum_real (n : ℕ) (f : ℕ → Measure Point) [∀ i, IsFiniteMeasure (f i)]
    (S : Set Point) :
    (∑ i ∈ Finset.range n, f i).real S = ∑ i ∈ Finset.range n, (f i).real S := by
  simp only [measureReal_def, sum_apply]
  exact ENNReal.toReal_sum (fun i _ => measure_ne_top (f i) S)

theorem layer_real (P J : ℕ) (A : Grid) {S : Set Point} (hs : MeasurableSet S) :
    (layer P J A).real S = score P J A S := by
  simp only [layer, sum_real, measureReal_nnreal_smul_apply, NNReal.coe_natCast,
    segment_real hs, score]

def flip (S : Set Point) : Set Point := Prod.swap ⁻¹' S

@[simp] theorem flip_flip (S : Set Point) : flip (flip S) = S := by ext; simp [flip]

def cross (μ ν : Measure Point) : Measure Point := μ + ν.map Prod.swap

instance (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (cross μ ν) := by unfold cross; infer_instance

theorem cross_real (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set Point} (hs : MeasurableSet S) :
    (cross μ ν).real S = μ.real S + ν.real (flip S) := by
  rw [cross, measureReal_add_apply, measureReal_def (μ := ν.map _),
    Measure.map_apply measurable_swap hs]
  rfl

namespace Data

variable (D : Data) {a b : ℕ}

/-- One array and the transpose of the array for the exchanged sides. -/
def lines (a b : ℕ) : Measure Point :=
  cross (layer (10 * b + 1) (10 * a) (D.board a b))
    (layer (10 * a + 1) (10 * b) (D.board b a))

instance (a b : ℕ) : IsFiniteMeasure (D.lines a b) := by unfold lines; infer_instance

def value (a b : ℕ) (S : Set Point) : ℝ :=
  score (10 * b + 1) (10 * a) (D.board a b) S

def price (a b : ℕ) (S : Set Point) : ℝ :=
  D.value a b S + D.value b a (flip S) + scale * volume.real (S ∩ patch a b)

theorem lines_real (a b : ℕ) {S : Set Point} (hs : MeasurableSet S) :
    (D.lines a b).real S = D.value a b S + D.value b a (flip S) := by
  rw [lines, cross_real _ _ hs, layer_real _ _ _ hs,
    layer_real _ _ _ (show MeasurableSet (flip S) from measurable_swap hs)]
  rfl

private theorem value_rect (a b : ℕ) : D.value a b (rect a b) = D.cost a b := by
  unfold value cost score size
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j hj => ?_
  rw [fraction_board (Finset.mem_range.mp hp) (Finset.mem_range.mp hj), mul_one]

def field {D : Data} (h : D.Checked) (L : LineTotals) (ha : 14 ≤ a) (hb : 14 ≤ b) :
    Lines L a b where
  μ := D.lines a b
  finite := measure_ne_top _ _
  total := by
    have e : flip (rect a b) = rect b a := Set.ext fun _ => and_comm
    have hm : MeasurableSet (rect a b) := measurableSet_Icc.prod measurableSet_Icc
    rw [D.lines_real a b hm, e, value_rect, value_rect,
      h.cost_eq L ha hb, h.cost_eq L hb ha]
    rfl

/-- Both local inputs use a finite patch. On the wall test domain the
only visible edge of this patch is its lower edge at height 5.8. -/
def area : Measure Point := (scale : ℝ≥0) • volume.restrict (patch 15 15)

instance : IsFiniteMeasure area := by
  have : IsFiniteMeasure (volume.restrict (patch 15 15)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  unfold area
  infer_instance

def refs : References where
  corner := cross (layer 76 76 D.corner) (layer 76 76 D.corner) + area
  wall := cross (layer 59 90 D.along) (layer 91 58 D.across) + area

theorem area_real {S : Set Point} (hs : MeasurableSet S) :
    area.real S = scale * volume.real (S ∩ patch 15 15) := by
  rw [area, measureReal_nnreal_smul_apply, NNReal.coe_natCast, measureReal_restrict_apply hs]

theorem corner_real {S : Set Point} (hs : MeasurableSet S) :
    D.refs.corner.real S = score 76 76 D.corner S + score 76 76 D.corner (flip S) +
      scale * volume.real (S ∩ patch 15 15) := by
  rw [refs, measureReal_add_apply, cross_real _ _ hs, layer_real _ _ _ hs,
    layer_real _ _ _ (show MeasurableSet (flip S) from measurable_swap hs), area_real hs]

theorem wall_real {S : Set Point} (hs : MeasurableSet S) :
    D.refs.wall.real S = score 59 90 D.along S + score 91 58 D.across (flip S) +
      scale * volume.real (S ∩ patch 15 15) := by
  rw [refs, measureReal_add_apply, cross_real _ _ hs, layer_real _ _ _ hs,
    layer_real _ _ _ (show MeasurableSet (flip S) from measurable_swap hs), area_real hs]

end Data
end Layout

end SquarePacking.Finite.SixDeletions
