module

public import SquarePacking.WastedSpace.SharpWaste.Phase
public import SquarePacking.WastedSpace.OrientationThreshold.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated phase bound for arbitrary square packings

The prediction error costs a multiple of the waste divided by the angular
cutoff. Straightening costs the cutoff times the square of the waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- A single pair of constants works for any positive cutoff up to `δ`,
both choices of direction and every fractional part. -/
theorem exists_lineLoss_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ : ℝ}, 0 ≤ r → 0 < τ → τ ≤ δ →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      (∫⁻ x in Icc 0 (k + r), shortfall r (lineLoss P.pinwheelCompletion d τ x)) ≤
        ENNReal.ofReal (C * (P.waste / τ + τ * P.waste ^ 2)) := by
  obtain ⟨A, δ₁, hA, h₁, predict⟩ := exists_gridPhase_section_prediction
  obtain ⟨B, δ₂, hB, h₂, grad⟩ := exists_gridPhaseSpeed_gradient_bound
  obtain ⟨D, hD, move⟩ := exists_flow_displacement_bound.{0}
  let δ := min 1 (min (Real.sqrt δ₁) (Real.sqrt δ₂))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨2 * A + 4 * D * B, δ, by positivity, hδ, ?_⟩
  intro k n r τ hr ht hτ P d
  let L := (k : ℝ) + r
  let E := P.waste
  let tile := P.pinwheelCompletion
  let q := gridPhaseRate d tile τ
  let pad := D * E
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := P.waste_nonneg hL hL
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hq : ContDiff ℝ 1 q := (contDiff_gridPhaseRate d tile hd ht.le).of_le (by simp)
  have hvol := P.volume_pinwheelCompletion_uncovered hL
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol.le
  have t₁ := hτ.trans (min_le_left ..)
  have t₂ : τ ^ 2 ≤ δ₁ := by
    simpa [Real.sq_sqrt h₁.le] using pow_le_pow_left₀ ht.le
      (hτ.trans ((min_le_right ..).trans (min_le_left ..))) 2
  have t₃ : τ ^ 2 ≤ δ₂ := by
    simpa [Real.sq_sqrt h₂.le] using pow_le_pow_left₀ ht.le
      (hτ.trans ((min_le_right ..).trans (min_le_right ..))) 2
  have hpred := predict hL (sq_pos_of_pos ht) t₂ P d
  have hgrad := grad hL (sq_nonneg _) t₃ P
  rw [Real.sqrt_sq ht.le] at hpred hgrad
  obtain ⟨s, F, hs, _, pred⟩ := hpred
  obtain ⟨ig, mg⟩ := hgrad
  let e (x : ℝ) := ‖d.phase tile (x, L) - gridPhase (F.predictedLift q (x, L))‖ₑ
  have point (x : ℝ) (hx : x ∈ Icc 0 L) :
      shortfall r (lineLoss tile d τ x) ≤ e x + stripVariation q pad x := by
    have hw : d.width L L = L := by cases d <;> rfl
    have hh : d.height L L = L := by cases d <;> rfl
    have edge := d.pinwheel_phase_on_boundary P hL hL (x := x) (t := L)
      (by rwa [hw]) (Or.inr hh.symm)
    dsimp only [e, tile]
    rw [edge]
    apply exit_comparison tile hd d ht.le k (by change s ≤ L; linarith) F
    intro t
    have hm := move _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
      P.pinwheelCompletion_tilted hf d _ _ F (F.label (x, L)) L t
    rw [hvol, ENNReal.toReal_ofReal hE, F.position_label (x, L)] at hm
    exact hm
  have hw := nonSlitWaste_le_waste P hL (τ ^ 2)
  have cost : (∫⁻ x in Icc 0 L, e x) ≤ ENNReal.ofReal (2 * A * (E / τ)) := by
    apply (pred L hL).trans
    apply ENNReal.ofReal_le_ofReal
    have aux : E ≤ E / τ := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hE t₁)
    change A * (E + _) ≤ _
    rw [show 2 * A * (E / τ) = A * (E / τ + E / τ) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add aux (div_le_div_of_nonneg_right hw ht.le)) hA.le
  have variation : (∫⁻ x, stripVariation q pad x) ≤ ENNReal.ofReal (4 * D * B * (τ * E ^ 2)) := by
    rw [lintegral_stripVariation hq]
    have bound := (OrientationThreshold.transverse_of_gradient P hL ht.le d ig).trans
      (ENNReal.ofReal_le_ofReal mg)
    apply (mul_le_mul_right bound _).trans
    have hp : 0 ≤ 2 * pad := by dsimp [pad]; positivity
    rw [← ENNReal.ofReal_mul hp]
    apply ENNReal.ofReal_le_ofReal
    have t := mul_le_mul_of_nonneg_right (show τ ^ 2 ≤ τ by nlinarith) hE
    have b := add_le_add t (mul_le_mul_of_nonneg_left hw ht.le)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hB.le) hp).trans_eq
    dsimp only [pad, E]; ring
  apply (setLIntegral_mono' measurableSet_Icc point).trans
  rw [lintegral_add_right _ (measurable_stripVariation hq pad)]
  apply (add_le_add cost ((setLIntegral_le_lintegral _ _).trans variation)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (2 * A + 4 * D * B) * (E / τ + τ * E ^ 2)
  linarith only [show 0 ≤ 2 * A * (τ * E ^ 2) by positivity,
    show 0 ≤ 4 * D * B * (E / τ) by positivity]

end SquarePacking.WastedSpace.SharpWaste
