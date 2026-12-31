module

public import SquarePacking.SquareCovering.Sharp.Completion

/-! # Local excess with multiplicity and its first moment -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- Each extra tile contributes separately, including outside the walls.
Using the remainders makes the field a finite sum of disk measures. -/
def localMass (t : Fin n → UnitSquare) (L r : ℝ) (p : Point) : ℝ≥0∞ :=
  ∑ i, localWaste (remainder t L i) r p

@[simp] theorem localMass_ne_top (t : Fin n → UnitSquare) (L r : ℝ) (p : Point) :
    localMass t L r p ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => localWaste_ne_top _ _ _

theorem measurable_localMass (t : Fin n → UnitSquare) (L r : ℝ) :
    Measurable (localMass t L r) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_localWaste ..

theorem localMass_eq (c : Covers t (rect L L)) (r : ℝ) (p : Point) :
    localMass t L r p = ∫⁻ x in disk p r, ENNReal.ofReal (excessDensity t L x) := by
  have eq (x : Point) : ENNReal.ofReal (excessDensity t L x) =
      ∑ i, (remainder t L i).indicator (1 : Point → ℝ≥0∞) x := by
    rw [c.density_eq]
    have pos (i : Fin n) (_ : i ∈ Finset.univ) :
        0 ≤ (remainder t L i).indicator (1 : Point → ℝ) x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    rw [ENNReal.ofReal_sum_of_nonneg pos]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : x ∈ remainder t L i <;> simp [h]
  simp_rw [eq]
  have m (i : Fin n) : Measurable ((remainder t L i).indicator (1 : Point → ℝ≥0∞)) :=
    measurable_const.indicator (measurable_remainder t L i)
  rw [lintegral_finsetSum _ fun i _ => m i]
  unfold localMass
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (measurable_remainder t L i)]
  simp [localWaste, Measure.restrict_apply, measurable_remainder, inter_comm]

theorem total_remainders (c : Covers t (rect L L)) (hl : 0 ≤ L) :
    ∑ i, volume (remainder t L i) = ENNReal.ofReal (n - L ^ 2) := by
  have finite (i : Fin n) : volume (remainder t L i) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (show remainder t L i ⊆ (t i).closedTile
      from sdiff_subset))
  rw [← (c.integral_density hl).2.2, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => measureReal_nonneg)]
  simp only [measureReal_def, ENNReal.ofReal_toReal (finite _)]

theorem mass_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (r : ℝ) :
    ∫⁻ p, localMass t L r p = diskArea r * ENNReal.ofReal (n - L ^ 2) := by
  unfold localMass
  rw [lintegral_finsetSum _ fun i _ => measurable_localWaste (remainder t L i) r]
  simp_rw [lintegral_localWaste]
  rw [← Finset.mul_sum, total_remainders c hl]

/-- The disk mass dominates the set-based error used in the compactness argument. -/
theorem exceptional_le_mass (t : Fin n → UnitSquare) (L r : ℝ) (p : Point) :
    localWaste (exceptional t L) r p ≤ localMass t L r p := by
  rw [localWaste, exceptional, inter_iUnion]
  simpa only [tsum_fintype, localMass, localWaste] using measure_iUnion_le (μ := volume)
    (fun i => disk p r ∩ remainder t L i)

/-- The same mass controls angular error across tile contacts and the walls. -/
theorem mass_control :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 0 ≤ L →
      Covers t (rect L L) → Control t L (fun p => K * (localMass t L 12 p).toReal) := by
  obtain ⟨K, hk, bound⟩ := exists_angle_control.{0}
  refine ⟨K, hk, fun {n t L} hl c => ?_⟩
  have plane (p : Point) : ∃ i, p ∈ (complete t L i).closedTile := by
    obtain ⟨i, hi, _⟩ := c.label hl p
    exact ⟨i, hi⟩
  have fi := integrable_toReal_of_lintegral_ne_top
    ((measurable_localMass t L 12).aemeasurable (μ := volume)) (by
      rw [mass_integral c hl]
      exact ENNReal.mul_ne_top (diskArea_ne_top _) ENNReal.ofReal_ne_top)
  refine ⟨fun p => by positivity, fi.const_mul _, ?_⟩
  rintro p x y a b hx hy ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
  exact (bound _ _ _ (measurable_exceptional t L) (complete_overlaps t hl)
    plane p i j ⟨x, hx, hi⟩ ⟨y, hy, hj⟩).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (localMass_ne_top _ _ _ _) (exceptional_le_mass ..)) hk.le)

end SquarePacking.SquareCovering.Sharp
