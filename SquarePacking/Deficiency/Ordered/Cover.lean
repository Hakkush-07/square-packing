module

public import SquarePacking.Deficiency.Ordered.Split
public import SquarePacking.Deficiency.Ordered.Test
import Mathlib.Tactic.Linarith

/-! # From coverage to phase tests

A point missed by all the arcs costs at most the height bound of the
test. Elsewhere one covering arc suffices, since the test is nonnegative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Ordered

variable (a : ℕ → Arc)

def energy (n : ℕ) := ∑ i ∈ Finset.Ico 0 n, (a (i + 1)).tilt ^ 2

def travelError (n : ℕ) := ∑ i ∈ Finset.Ico 0 n, |(a (i + 1)).travel - (a (i + 1)).tilt|

def sample (s : Finset ℕ) (h : ℝ → ℝ) :=
  ∑ i ∈ s, |(a (i + 1)).tilt| * h (a (i + 1)).start

namespace Test

variable {a} {h : ℝ → ℝ} {B K : ℝ} (ht : Test h B K)

include ht

private theorem pointwise (a : ℕ → Arc) (s : Finset ℕ) (z : ℝ) :
    h z ≤ (missed a s).indicator (fun _ => B) z +
      ∑ i ∈ s, (a (i + 1)).cuts.indicator h z := by
  have nn (i : ℕ) (_ : i ∈ s) : 0 ≤ (a (i + 1)).cuts.indicator h z :=
    indicator_nonneg (fun x _ => ht.nonneg x) _
  by_cases hz : z ∈ missed a s
  · rw [indicator_of_mem hz]
    exact (ht.bounded z).trans (le_add_of_nonneg_right (Finset.sum_nonneg nn))
  · rw [indicator_of_notMem hz, zero_add]
    unfold missed at hz
    simp only [mem_ofPred, not_forall, not_not] at hz
    obtain ⟨i, hi, hit⟩ := hz
    simpa only [indicator_of_mem hit] using Finset.single_le_sum nn hi

private theorem count_hits (a : ℕ → Arc) (s : Finset ℕ) :
    (∫ z in (0 : ℝ)..1, h z) ≤ unitPeriod.real (missed a s) * B +
      ∑ i ∈ s, ∫ z, (a (i + 1)).cuts.indicator h z ∂unitPeriod := by
  have ih : Integrable h unitPeriod :=
    ht.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have im := (integrable_const (μ := unitPeriod) B).indicator (measurable_missed a s)
  have ia (i : ℕ) (_ : i ∈ s) := ih.indicator (a (i + 1)).measurable_cuts
  have e := integral_mono ih (im.add (integrable_finsetSum s ia)) (ht.pointwise a s)
  simp only [Pi.add_apply] at e
  rw [integral_add im (integrable_finsetSum s ia), integral_finsetSum s ia,
    integral_indicator_const B (measurable_missed a s), smul_eq_mul] at e
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact e

/-- Estimate from the missed measure, with the same global error
allowances for any subset of the columns. -/
theorem cover {s : Finset ℕ} {n : ℕ} {m : ℝ} (hs : s ⊆ Finset.Ico 0 n)
    (hm : unitPeriod.real (missed a s) ≤ m) :
    (∫ z in (0 : ℝ)..1, h z) ≤ sample a s h +
      B * (m + travelError a n) + K * energy a n / 2 := by
  refine (ht.count_hits a s).trans ?_
  have bound := add_le_add (mul_le_mul_of_nonneg_right hm ht.bound_nonneg)
    (Finset.sum_le_sum (s := s) fun i _ => ht.arc_integral (a (i + 1)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum] at bound
  have eq : (∑ i ∈ s, (a (i + 1)).tilt ^ 2) ≤ energy a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  have el : (∑ i ∈ s, |(a (i + 1)).travel - (a (i + 1)).tilt|) ≤ travelError a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _
  unfold sample
  linarith only [bound, mul_le_mul_of_nonneg_left eq ht.slope_nonneg,
    mul_le_mul_of_nonneg_left el ht.bound_nonneg]

end Test

end SquarePacking.Deficiency.Ordered
