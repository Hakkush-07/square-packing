module

public import SquarePacking.SquareCovering.Sharp.CleanColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A global integral bound for replacing unit traces by transported traces -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

/-- This discrepancy vanishes at ordinary points of single coverage. Keeping the
actual value also on edges makes the trace comparison pointwise in the height. -/
def phaseGap (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (p : Point) :=
  ‖physicalPhase t L d p - character t L d p‖

theorem gap_measurable (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) :
    Measurable (phaseGap t L d) :=
  (((measurable_fullPhase ..).comp d.physical.symm.continuous.measurable).sub
    (measurable_character t L d)).norm

theorem gap_bound (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) (p : Point) :
    phaseGap t L d p ≤ (1 + 2 * (localCount 1).toReal) + 1 :=
  (norm_sub_le ..).trans (add_le_add (phase_bound c hl opt d _)
    (norm_axialPhase ..).le)

theorem gap_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) :
    Integrable (phaseGap t L d) ∧
      (∫ p, phaseGap t L d p) ≤ 4 * (n - L ^ 2 : ℝ) := by
  have cmp : ∀ᵐ p ∂volume, phaseGap t L d p ≤ 4 * excessDensity t L p := by
    filter_upwards [unit_or_multiple c hl opt d, completed_phase_error c hl opt] with p h approx
    rcases h with big | single
    · obtain ⟨i, hit, _⟩ := c.label hl p
      have e := approx d i hit
      let a := (d.sectionTile (complete t L i)).verticalPhase (d.physical.symm p)
      have norm : ‖a - character t L d p‖ ≤ 2 := (norm_sub_le ..).trans_eq
        (by norm_num [a, UnitSquare.verticalPhase, character])
      apply (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
      exact (add_le_add e norm).trans (by linarith)
    rw [phaseGap, physicalPhase, Function.comp_apply, single, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (c.density_nonneg _)
  obtain ⟨ii, eq, _⟩ := c.integral_density hl
  have ig : Integrable (phaseGap t L d) :=
    (ii.const_mul 4).mono' (gap_measurable ..).aestronglyMeasurable (cmp.mono fun p hp =>
      (Real.norm_of_nonneg (show 0 ≤ phaseGap t L d p from norm_nonneg _)).trans_le hp)
  exact ⟨ig, (integral_mono_ae ig (ii.const_mul 4) cmp).trans_eq
    (by rw [integral_const_mul, eq])⟩

def traceCost (t : Fin n → UnitSquare) (L R : ℝ) (z : Point) :=
  ∫ x in Icc (z.1 - R) (z.1 + R), phaseGap t L .vertical (x, z.2)

theorem trace_mass (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (pr : 0 < R) :
    Integrable (traceCost t L R) ∧
      (∫ z, traceCost t L R z) ≤ 8 * R * (n - L ^ 2 : ℝ) := by
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨ig, cost⟩ := gap_integral c hl opt .vertical
  obtain ⟨ii, eq⟩ := integral_translates μ (measurable_id'.prodMk (measurable_const (a := (0 : ℝ))))
    (gap_measurable t L .vertical) ig
  have rep : traceCost t L R = fun z => ∫ u, phaseGap t L .vertical (z + (u, 0)) ∂μ := by
    funext z
    have e : (fun u => z.1 + u) ⁻¹' Icc (z.1 - R) (z.1 + R) = Icc (-R) R := by
      ext y; simp [sub_eq_add_neg]
    have h := (measurePreserving_add_left volume z.1).setIntegral_preimage_emb
      (Homeomorph.addLeft z.1).measurableEmbedding
      (fun x => phaseGap t L .vertical (x, z.2)) (Icc (z.1 - R) (z.1 + R))
    rw [e] at h
    have add (u : ℝ) : z + (u, 0) = (z.1 + u, z.2) := by ext <;> simp
    simpa only [μ, traceCost, add] using h.symm
  rw [rep]
  refine ⟨ii, eq.trans_le ?_⟩
  have a : μ.real univ = 2 * R := by
    unfold μ
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [a]
  exact (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 2 * R)).trans_eq (by ring)

end SquarePacking.SquareCovering.Sharp
