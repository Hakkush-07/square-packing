module

public import SquarePacking.SquareCovering.Sharp.Edges
public import SquarePacking.SquareCovering.Sharp.Phase
public import SquarePacking.Transport.PhaseEdgeFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Normal phase flux on overlapping tile edges -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp


variable {n : ℕ} {t : Fin n → UnitSquare} {L r K : ℝ}

private theorem flux_at (d : TransportDirection) (q : UnitSquare) (C f : Point → ℝ)
    (p : Point) (cap : C p ≤ 1) {w : ℝ≥0∞} (hw : w ≠ ⊤) (hk : 0 ≤ K)
    (close : C p ≠ 0 → |f p - Real.tan q.signedAngle| ≤ K * w.toReal) :
    d.phaseEdgeFlux q C f p ≤ ENNReal.ofReal (2 * K) * w := by
  let z := d.physical.symm p
  let a := q.signedAngle
  let Q := d.sectionTile q
  change ENNReal.ofReal (C p * ‖Q.verticalPhase z - gridPhase z.2‖ *
    (if (Q.coord z).2 = -1 / 2 ∨ (Q.coord z).2 = 1 / 2 then
      |Real.cos a + f p * Real.sin a| else |f p * Real.cos a - Real.sin a|)) ≤ _
  split
  next h => simp [Q.verticalPhase_on_end z h]
  next =>
    by_cases e : C p = 0
    · simp [e]
    have hc : Real.cos a ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      apply abs_lt.mp
      rw [show |a| = q.inclination from q.abs_signedAngle]
      linarith only [q.inclination_le, Real.pi_pos]
    have speed : |f p * Real.cos a - Real.sin a| ≤ K * w.toReal := by
      have eq : f p * Real.cos a - Real.sin a = (f p - Real.tan a) * Real.cos a := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp
      rw [eq, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (close e)
    have jump : C p * ‖Q.verticalPhase z - gridPhase z.2‖ ≤ 2 := by
      apply (mul_le_of_le_one_left (norm_nonneg _) cap).trans
      simpa [UnitSquare.verticalPhase, one_add_one_eq_two] using
        norm_sub_le (Q.verticalPhase z) (gridPhase z.2)
    apply le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul jump speed (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)))
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hw]

/-- End edges give no jump. On lateral edges a slope comparison is needed
only where the cutoff is active. The right side counts all edges of each
tile separately and needs no disjointness between original tiles. -/
theorem phase_flux (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hr : 0 ≤ r) (hk : 0 ≤ K) (d : TransportDirection) (C f : Point → ℝ)
    (cap : ∀ p, C p ≤ 1)
    (close : ∀ i p, p ∈ (complete t L i).closedTile → C p ≠ 0 →
      |f p - Real.tan (complete t L i).signedAngle| ≤ K * (localMass t L r p).toReal) :
    ∑' i, (complete t L i).canonical.boundaryLIntegral
        (d.phaseEdgeFlux (complete t L i) C f) ≤
      4 * ENNReal.ofReal (2 * K) * (localCount r * ENNReal.ofReal (n - L ^ 2)) := by
  calc
    _ ≤ ∑' i, 4 * ENNReal.ofReal (2 * K) *
        ⨆ p ∈ (complete t L i).closedTile, localMass t L r p := by
      refine tsum_le_tsum fun i => ?_
      apply ((complete t L i).canonical.boundaryLIntegral_le _).trans
      rw [mul_assoc, UnitSquare.closedTile_canonical]
      apply mul_le_mul_right _ 4
      refine iSup_le fun p => iSup_le fun hp => ?_
      apply (flux_at d _ C f p (cap p) (localMass_ne_top t L r p) hk (close i p hp)).trans
      apply mul_le_mul_right
      exact le_iSup₂_of_le p hp le_rfl
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (sum_mass_sup c hl opt hr) _

end SquarePacking.SquareCovering.Sharp
