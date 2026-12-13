module

public import SquarePacking.Piercing.Fractional
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # A dual lower bound for fractional piercing

A finite weighted family of moving test tiles can have large overlap at every
stage. It suffices to bound the limiting overlap at each fixed point.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The total test weight covering a point, including the closed tile boundaries. -/
def testLoad (w : ι → ℝ≥0) (q : ι → UnitCube d) (p : Point d) : ℝ≥0∞ :=
  ∑ i, (q i).closedTile.indicator (fun _ => (w i : ℝ≥0∞)) p

/-- Reverse Fatou for a finite cover measure. A common bound at one fixed
stage, or a rate of convergence uniform over the container, is unnecessary. -/
theorem fractionalNumber_lower_of_limsup {L : ℝ} (w : ι → ℝ≥0) (q : ℕ → ι → UnitCube d)
    (inside : ∀ n i, (q n i).closedTile ⊆ container d L) {C : ℝ≥0} (hC : 0 < C)
    (overlap : ∀ p ∈ container d L, limsup (fun n => testLoad w (q n) p) atTop ≤ C) :
    (∑ i, (w i : ℝ≥0∞)) / C ≤ fractionalNumber d L := by
  classical
  refine le_iInf fun μ => le_iInf fun cover => ?_
  let W : ℝ≥0∞ := ∑ i, (w i : ℝ≥0∞)
  have meas (n i) : Measurable ((q n i).closedTile.indicator (fun _ => (w i : ℝ≥0∞))) :=
    measurable_const.indicator (q n i).isClosed_closedTile.measurableSet
  have lower (n) : W ≤ ∫⁻ p, testLoad w (q n) p ∂μ := by
    unfold testLoad
    rw [lintegral_finsetSum _ (fun i _ => meas n i)]
    apply Finset.sum_le_sum
    intro i _
    rw [lintegral_indicator_const (q n i).isClosed_closedTile.measurableSet]
    simpa using mul_le_mul_of_nonneg_left (cover.2 _ (inside n i))
      (show 0 ≤ (w i : ℝ≥0∞) from zero_le)
  have bound (n) : (fun p => testLoad w (q n) p) ≤ᵐ[μ] fun _ => W := by
    apply ae_of_all
    intro p
    apply Finset.sum_le_sum
    intro i _
    exact indicator_le_self _ _ _
  have allPoints (p) : limsup (fun n => testLoad w (q n) p) atTop ≤ C := by
    by_cases hp : p ∈ container d L
    · exact overlap p hp
    · have miss (n i) : p ∉ (q n i).closedTile := fun h => hp (inside n i h)
      simp [testLoad, miss]
  have total_finite : W ≠ ∞ := by simp [W]
  have mass : W ≤ (C : ℝ≥0∞) * μ univ := calc
    W ≤ limsup (fun n => ∫⁻ p, testLoad w (q n) p ∂μ) atTop := by
      apply le_limsup_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n, hn⟩ := hb.exists
      exact (lower n).trans hn
    _ ≤ ∫⁻ p, limsup (fun n => testLoad w (q n) p) atTop ∂μ :=
      limsup_lintegral_le (fun _ => W) (fun n => Finset.measurable_sum _ (fun i _ => meas n i))
        bound (by rw [lintegral_const]; exact ENNReal.mul_ne_top total_finite cover.1.ne)
    _ ≤ ∫⁻ _ : Point d, (C : ℝ≥0∞) ∂μ := lintegral_mono allPoints
    _ = _ := lintegral_const _
  exact (ENNReal.div_le_iff' (ENNReal.coe_ne_zero.mpr hC.ne') ENNReal.coe_ne_top).mpr mass

end SquarePacking.Piercing
