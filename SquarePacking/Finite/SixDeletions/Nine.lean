module

public import SquarePacking.Finite.SixDeletions.Directions
public import SquarePacking.Finite.SixDeletions.Interpolation
public import SquarePacking.Finite.SixDeletions.Rows

/-! # A strict cover of side nine from the second replay

The side-nine array is measured in twentieths. Its lines are the images
of the tenth-grid lines by a homothety. The weights do not change.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Replay
open Layout

def shrink (p : Point) : Point := (p.1 / 2, p.2 / 2)

def measure (A : Grid) : Measure Point :=
  (cross (layer 181 180 A) (layer 181 180 A)).map shrink

instance (A : Grid) : IsFiniteMeasure (measure A) := by unfold measure; infer_instance

theorem measure_real (A : Grid) {S : Set Point} (hs : MeasurableSet S) :
    (measure A).real S =
      score 181 180 A (shrink ⁻¹' S) + score 181 180 A (flip (shrink ⁻¹' S)) := by
  have hm : Measurable shrink := by unfold shrink; fun_prop
  rw [measure, measureReal_def, Measure.map_apply hm hs, ← measureReal_def,
    cross_real _ _ (hm hs), layer_real _ _ _ (hm hs),
    layer_real _ _ _ (show MeasurableSet (flip _) from measurable_swap (hm hs))]

private theorem full (A : Grid) : (measure A).real univ = ↑(2 * size 181 180 A) := by
  have one : score 181 180 A univ = size 181 180 A := by
    have entry (p j) : fraction univ p j = 1 := by simp [fraction, part, Real.volume_real_Icc]
    simp only [score, size, Nat.cast_sum, entry, mul_one]
  rw [measure_real _ MeasurableSet.univ, preimage_univ, Layout.flip, preimage_univ, one,
    Nat.cast_mul, Nat.cast_ofNat, two_mul]

/-- Each selector index belongs to the paid set at most once. A test
passed at an ancestor remains valid on both children. -/
def NineBox {n : ℕ} (A : Grid) (t : Fin n → Tag) (r : Pose) : Prop :=
  ∃ (m : Mix) (lines : Values) (paid : Finset (Fin n)),
    LinesAt 181 180 181 180 A A (shrink ⁻¹' r.tile) (m.eval lines) ∧
    (∀ j ∈ paid, (t j).passes r) ∧
    ∀ i, 0 < m.weight i → (nineCross.threshold : ℝ) ≤
      lines i + ∑ j ∈ paid, ((t j).weight : ℝ)

structure Nine {n : ℕ} (A : Grid) (t : Fin n → Tag) : Prop where
  lines : 2 * size 181 180 A = nineCross.measureCost
  tags : ∑ i, (t i).weight = nineCross.selectorCost
  boxes : ∀ r : Pose, r.legal 9 → NineBox A t r

variable {n : ℕ} {A : Grid} {t : Fin n → Tag}

theorem NineBox.covers {q : UnitSquare} (h : NineBox A t (read q)) :
    (nineCross.threshold : ℝ) ≤ (measure A).real q.closedTile + ∑ j, (t j).selector.charge q := by
  classical
  obtain ⟨m, lines, paid, low, ok, goal⟩ := h
  have le := m.lower (a := fun i => lines i + ∑ j ∈ paid, ((t j).weight : ℝ)) goal
  rw [m.add, m.const] at le
  rw [measure_real A q.isClosed_closedTile.measurableSet]
  refine le.trans (add_le_add low.bound ?_)
  have pos (i) : 0 ≤ (t i).selector.charge q := by
    unfold Selector.charge
    split
    · exact (t i).selector.nonneg
    exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ paid)
    fun i _ _ => pos i)
  refine Finset.sum_le_sum fun i hi => ?_
  have accept : (t i).selector.accepts q := Tag.matches (ok i hi)
  rw [Selector.charge, ite_eq_left accept]
  exact le_rfl

def Nine.cover (h : Nine A t) : StrictCover nineCross.side nineCross.side nineCross.threshold where
  μ := measure A
  finite := measure_ne_top _ _
  count := n
  selector i := (t i).selector
  covers _ fit := NineBox.covers (h.boxes _ (legal_read fit))

theorem Nine.certified (h : Nine A t) : nineCross.Certified := by
  refine ⟨h.cover, (full A).trans (congrArg Nat.cast h.lines), ?_⟩
  change (∑ i, ((t i).weight : ℝ)) = _
  exact_mod_cast h.tags

theorem Nine.finite (h : Nine A t) (earlier : ∀ r ∈ earlierRows, r.Certified) :
    FiniteChecks := ⟨Or.inr h.certified, earlier⟩

end Replay

end SquarePacking.Finite.SixDeletions
