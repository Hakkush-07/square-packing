module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing the disk radius in a projection budget

The set of selected centres is fixed at each level. Inserting a new
rightmost centre adds exactly the smaller of the gap and the diameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Effective


/-- Projection of finitely many closed disks onto one coordinate. -/
def intervals (s : Finset ℝ) (r : ℝ) := ⋃ x ∈ s, Icc (x - r) (x + r)

def length (s : Finset ℝ) (r : ℝ) := volume.real (intervals s r)

private theorem finite_length (s : Finset ℝ) (r : ℝ) : volume (intervals s r) ≠ ⊤ := by
  induction s using Finset.induction_on_max with
  | empty => simp [intervals]
  | insert x s _ ih =>
    simp only [intervals, Finset.set_biUnion_insert] at ih ⊢
    exact measure_union_ne_top measure_Icc_lt_top.ne ih

theorem add_right {s : Finset ℝ} {x r : ℝ} (hs : s.Nonempty)
    (last : ∀ y ∈ s, y < x) (hr : 0 ≤ r) :
    length (insert x s) r = length s r + min (x - s.max' hs) (2 * r) := by
  let a := s.max' hs
  have ha : a ∈ s := s.max'_mem hs
  have limit (y) (h : y ∈ s) : y ≤ a := Finset.le_max' _ _ h
  have bound (z) (hz : z ∈ intervals s r) : z ≤ a + r := by
    obtain ⟨y, hy, -, top⟩ := mem_iUnion₂.mp hz
    exact top.trans (add_le_add_left (limit y hy) r)
  have ax := last a ha
  have eq : intervals (insert x s) r = intervals s r ∪ Icc (x - r) (x + r) := by
    simp [intervals, union_comm]
  unfold length
  rw [eq]
  change _ = _ + min (x - a) (2 * r)
  rcases lt_or_ge (a + r) (x - r) with gap | overlap
  · have dis : Disjoint (intervals s r) (Icc (x - r) (x + r)) :=
      disjoint_left.mpr fun z hz h => (bound z hz).not_gt (gap.trans_le h.1)
    rw [measureReal_union dis measurableSet_Icc (finite_length s r) measure_Icc_lt_top.ne,
      Real.volume_real_Icc, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · have trim : intervals s r ∪ Icc (x - r) (x + r) = intervals s r ∪ Ioc (a + r) (x + r) := by
      ext z
      constructor
      · rintro (h | ⟨lo, hi⟩)
        · exact .inl h
        rcases le_or_gt z (a + r) with hz | hz
        · exact .inl (mem_iUnion₂.mpr ⟨a, ha, by linarith, hz⟩)
        exact .inr ⟨hz, hi⟩
      · rintro (h | ⟨lo, hi⟩)
        · exact .inl h
        exact .inr ⟨overlap.trans lo.le, hi⟩
    have dis : Disjoint (intervals s r) (Ioc (a + r) (x + r)) :=
      disjoint_left.mpr fun z hz h => (bound z hz).not_gt h.1
    rw [trim, measureReal_union dis measurableSet_Ioc (finite_length s r) measure_Ioc_lt_top.ne,
      Real.volume_real_Ioc, min_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/-- Cross-multiplied monotonicity of projected length divided by radius. -/
theorem radius (s : Finset ℝ) {r R : ℝ} (hr : 0 < r) (le : r ≤ R) :
    r * length s R ≤ R * length s r := by
  induction s using Finset.induction_on_max with
  | empty => simp [length, intervals]
  | insert x s last ih =>
    rcases s.eq_empty_or_nonempty with h | hs
    · subst s
      simp [length, intervals, Real.volume_real_Icc, max_eq_left (show 0 ≤ R + R by linarith),
        max_eq_left (show 0 ≤ r + r by linarith)]
      nlinarith
    rw [add_right hs last (hr.le.trans le), add_right hs last hr.le, mul_add, mul_add]
    refine add_le_add ih ?_
    have pos := last _ (s.max'_mem hs)
    rw [mul_min_of_nonneg _ _ (hr.le.trans le)]
    apply le_min
    · exact mul_le_mul le (min_le_left ..) (by apply le_min <;> linarith) (hr.le.trans le)
    · exact (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le).trans_eq (by ring)

/-- Mean of the two projection lengths at the given level. -/
def mean (X Y : ℝ → Finset ℝ) (R t : ℝ) := (length (X t) R + length (Y t) R) / 2

theorem cap {X Y : ℝ → Finset ℝ} {r R u v B : ℝ}
    (hr : 0 < r) (le : r ≤ R) (hu : 0 ≤ u) (uv : u ≤ v)
    (small : IntervalIntegrable (mean X Y r) volume 0 v)
    (large : IntervalIntegrable (mean X Y R) volume 0 u)
    (budget : (∫ t in (0 : ℝ)..v, mean X Y r t) ≤ r * B) :
    (∫ t in (0 : ℝ)..u, mean X Y R t) ≤ R * B := by
  have sub := small.mono_set (show uIcc 0 u ⊆ uIcc 0 v by
    rw [uIcc_of_le hu, uIcc_of_le (hu.trans uv)]
    exact Icc_subset_Icc le_rfl uv)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 v)] mean X Y r :=
    Filter.Eventually.of_forall fun t => by
      change 0 ≤ mean X Y r t
      unfold mean length
      positivity
  have b := (intervalIntegral.integral_mono_interval le_rfl hu uv nonneg small).trans budget
  have point (t) (_ : t ∈ Icc 0 u) : r * mean X Y R t ≤ R * mean X Y r t := by
    unfold mean
    linarith [radius (X t) hr le, radius (Y t) hr le]
  have h := intervalIntegral.integral_mono_on hu (large.const_mul r) (sub.const_mul R) point
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hr
  exact h.trans ((mul_le_mul_of_nonneg_left b (hr.le.trans le)).trans_eq (by ring))

end SquarePacking.Deficiency.Effective
