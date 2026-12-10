module

public import SquarePacking.Transport.PhaseTrace

/-! # Grid-phase flux across tile edges

The phase jump vanishes on entry and exit edges. The normal speed on either
lateral edge is controlled by local waste wherever the angular cutoff is active.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

/-- Absolute phase jump times normal speed, in physical coordinates. The
section frame interchanges the axes for horizontal transport. At a corner the
phase jump is zero, so the choice of normal there does not affect the integral. -/
def TransportDirection.phaseEdgeFlux (d : TransportDirection) (q : UnitSquare)
    (cutoff slope : Point → ℝ) (p : Point) : ℝ≥0∞ :=
  let z := d.physical.symm p
  let frame := d.sectionTile q
  let t := (frame.coord z).2
  let θ := q.signedAngle
  let speed := if t = -1 / 2 ∨ t = 1 / 2 then |Real.cos θ + slope p * Real.sin θ|
    else |slope p * Real.cos θ - Real.sin θ|
  ENNReal.ofReal (cutoff p * ‖frame.verticalPhase z - gridPhase z.2‖ * speed)

universe u

/-- The sum of the relative-background fluxes around all four edges is at most
a universal constant times uncovered area, in either transport direction. -/
theorem exists_phase_edge_flux_bound :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ δ > (0 : ℝ), ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (d : TransportDirection) {σ τ : ℝ}, 0 < σ → σ ≤ τ → τ ≤ δ →
      let C := angularCutoff tile σ
      let f := fun p => angularCutoff tile (2 * τ) p * averagedSlope tile p
      ∑' i, (tile i).canonical.boundaryLIntegral (d.phaseEdgeFlux (tile i) C f) ≤
        B * volume (⋃ i, (tile i).closedTile)ᶜ := by
  obtain ⟨c, _, hc, _, incline⟩ := exists_averagedInclination_bounds.{u}
  obtain ⟨K, hK, slope⟩ := exists_averagedSlope_tan_bound.{u}
  let M := ENNReal.ofReal (2 * K)
  refine ⟨4 * M * diskArea 12, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (diskArea_ne_top _),
    c * slopeCutoffAngle / 2, by positivity [slopeCutoffAngle_pos], ?_⟩
  intro ι tile hd d σ τ hσ hστ hτ C f
  let U := (⋃ i, (tile i).closedTile)ᶜ
  have hτpos := hσ.trans_le hστ
  have pointwise (i : ι) (p : Point) (hp : p ∈ (tile i).closedTile) :
      d.phaseEdgeFlux (tile i) C f p ≤ M * localWaste U 10 p := by
    let q := tile i
    let z := d.physical.symm p
    let frame := d.sectionTile q
    let θ := q.signedAngle
    change ENNReal.ofReal (C p * ‖frame.verticalPhase z - gridPhase z.2‖ *
      (if (frame.coord z).2 = -1 / 2 ∨ (frame.coord z).2 = 1 / 2 then
        |Real.cos θ + f p * Real.sin θ| else |f p * Real.cos θ - Real.sin θ|)) ≤ _
    split
    next hend => simp [frame.verticalPhase_on_end z hend]
    next =>
      by_cases hzero : C p = 0
      · simp [hzero]
      have active : |averagedInclination tile p| < 2 * σ := by
        by_contra! h
        apply hzero
        apply saturationBump.zero_of_le_dist
        change 2 ≤ dist (averagedInclination tile p / σ) 0
        rwa [Real.dist_0_eq_abs, abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      have cap : angularCutoff tile (2 * τ) p = 1 := by
        apply saturationBump.one_of_mem_closedBall
        change dist (averagedInclination tile p / (2 * τ)) 0 ≤ 1
        rw [Real.dist_0_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * τ),
          div_le_iff₀ (by positivity : 0 < 2 * τ), one_mul]
        linarith
      have small : q.inclination ≤ slopeCutoffAngle := by
        apply le_of_mul_le_mul_left _ hc
        linarith [(incline ι tile hd i p hp).1, le_abs_self (averagedInclination tile p)]
      have hcos : Real.cos θ ≠ 0 := by
        apply (Real.cos_pos_of_mem_Ioo _).ne'
        apply abs_lt.mp
        rw [show |θ| = q.inclination from q.abs_signedAngle]
        linarith [q.inclination_le, Real.pi_pos]
      have speed : |f p * Real.cos θ - Real.sin θ| ≤ K * (localWaste U 10 p).toReal := by
        have eq : f p * Real.cos θ - Real.sin θ = (f p - Real.tan θ) * Real.cos θ := by
          rw [Real.tan_eq_sin_div_cos]; field_simp
        rw [eq, abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        simpa only [f, cap, one_mul, θ, q, U] using slope ι tile hd i p hp small
      have hjump : ‖frame.verticalPhase z - gridPhase z.2‖ ≤ 2 := by
        simpa [UnitSquare.verticalPhase, one_add_one_eq_two] using
          norm_sub_le (frame.verticalPhase z) (gridPhase z.2)
      have phase : C p * ‖frame.verticalPhase z - gridPhase z.2‖ ≤ 2 :=
        (mul_le_of_le_one_left (norm_nonneg _) saturationBump.le_one).trans hjump
      apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul phase speed (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)))
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K),
        ENNReal.ofReal_toReal (localWaste_ne_top U 10 p)]
  calc
    _ ≤ ∑' i, (4 * M) * ⨆ p ∈ (tile i).closedTile, localWaste U 10 p := by
      apply tsum_le_tsum
      intro i
      apply ((tile i).canonical.boundaryLIntegral_le _).trans
      dsimp only
      rw [mul_assoc, UnitSquare.closedTile_canonical]
      apply mul_le_mul_right _ 4
      refine iSup_le fun p => iSup_le fun hp => (pointwise i p hp).trans ?_
      apply mul_le_mul_right
      exact le_iSup₂_of_le p hp le_rfl
    _ = (4 * M) * ∑' i, ⨆ p ∈ (tile i).closedTile, localWaste U 10 p := ENNReal.tsum_mul_left
    _ ≤ (4 * M) * (diskArea (10 + 1 + 1) * volume U) :=
      mul_le_mul_right (tsum_tile_sup_localWaste_le tile hd U 10) _
    _ = _ := by norm_num [mul_assoc, U]

end SquarePacking
