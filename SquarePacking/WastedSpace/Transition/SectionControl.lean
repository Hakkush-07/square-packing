module

public import SquarePacking.WastedSpace.SharpWaste.LossBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common flow for capped phase errors and straight sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

/-- The error from exceptional paths carries the cap u. Use u = 2
for the entire chord and u = r to test for an unwrapped line. -/
theorem section_control :
    ∃ A B D δ : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ : ℝ},
    0 ≤ r → 0 < τ → τ ≤ δ → ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
    let L := (k : ℝ) + r
    let tile := P.pinwheelCompletion
    let q := gridPhaseRate d tile τ
    ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s), s < 0 ∧
      (∀ x t : ℝ, |F.position t (F.label (x,L)) - x| ≤ D * P.waste) ∧
      (∀ u ≥ (0 : ℝ), (∫⁻ x in Icc 0 L, min (ENNReal.ofReal u)
        ‖d.phase tile (x,L) - gridPhase (F.predictedLift q (x,L))‖ₑ) ≤
        ENNReal.ofReal (A * (P.waste + u * (2 * (P.waste / τ))))) ∧
      ∀ w : ℝ, 0 ≤ w → (∫⁻ x, stripVariation q w x) ≤
        ENNReal.ofReal (B * w * τ * P.waste) := by
  obtain ⟨A, δ₁, hA, h₁, predict⟩ := exists_capped_section_prediction
  obtain ⟨B, δ₂, hB, h₂, grad⟩ := exists_gridPhaseSpeed_gradient_bound
  obtain ⟨D, hD, move⟩ := exists_flow_displacement_bound.{0}
  let δ := min 1 (min (Real.sqrt δ₁) (Real.sqrt δ₂))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨A,4 * B,D,δ,hA,by positivity,hD,hδ,?_⟩
  intro k n r τ hr ht hτ P d
  let L := (k : ℝ) + r
  let E := P.waste
  let tile := P.pinwheelCompletion
  let q := gridPhaseRate d tile τ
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
  have hw := nonSlitWaste_le_waste P hL (τ ^ 2)
  have widths (w : ℝ) (pw : 0 ≤ w) : (∫⁻ x, stripVariation q w x) ≤
      ENNReal.ofReal (4 * B * w * τ * E) := by
    rw [lintegral_stripVariation hq]
    have h := (OrientationThreshold.transverse_of_gradient P hL ht.le d ig).trans
      (ENNReal.ofReal_le_ofReal mg)
    apply (mul_le_mul_right h _).trans
    have hp : 0 ≤ 2 * w := by positivity
    rw [← ENNReal.ofReal_mul hp]
    apply ENNReal.ofReal_le_ofReal
    have t := mul_le_mul_of_nonneg_right (show τ ^ 2 ≤ τ by nlinarith) hE
    have b := add_le_add t (mul_le_mul_of_nonneg_left hw ht.le)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hB.le) hp).trans_eq
    dsimp only [E]; ring
  refine ⟨s,F,by linarith,?_,?_,widths⟩
  · intro x t
    have hm := move _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
      P.pinwheelCompletion_tilted hf d _ _ F (F.label (x, L)) L t
    rw [hvol, ENNReal.toReal_ofReal hE, F.position_label (x, L)] at hm
    exact hm
  intro u hu
  apply (pred L hL u hu).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hu
  rw [two_mul]
  exact add_le_add ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right hE t₁))
    (div_le_div_of_nonneg_right hw ht.le)

end SquarePacking.WastedSpace.Transition
