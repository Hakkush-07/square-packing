module

public import SquarePacking.WastedSpace.SharpWaste.WindowTilt
public import SquarePacking.WastedSpace.SharpWaste.WindowTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Propagation of a fitted phase in an actual packing

The only smallness hypothesis involves the anchor integral and
the swept hole budget. The estimate is uniform in both time
directions, the interval length and the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Separate costs for transport of an arbitrary moment. They use the
same smallness threshold and the same swept budget as the phase fit. -/
theorem packing_window_costs :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → l + 2 ≤ r →
      t₀ ∈ Icc l r → (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) →
      let B := Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      let D := 2 * anchorTilt tile δ d a b t₀ + A * B
      D ≤ δ / 2 → ∀ t ∈ Icc l r,
        windowCost F a b l r v ≤ C * B ∧
        windowCost F a b l r (windowSource tile δ d) ≤ C * D * B ∧
        (∫ y in Icc a b, pathResidual (phaseSection tile d t₀) (phaseSection tile d t)
          (F.position t) (sourceIntegral F t (windowSource tile δ d)) y) ≤ C * B := by
  obtain ⟨A, ha, tilt⟩ := window_tilt
  obtain ⟨J, hj, flow⟩ := packing_flow
  obtain ⟨Q, hq, src⟩ := source_gradient
  obtain ⟨R, hr, residual⟩ := window_residual
  let C := R + 5 * J + Q
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, A, hc, ha, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab time anchor wide B D low t ht
  have lr := anchor.1.trans anchor.2
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have h := tilt tile hd hp hs' d F ab time anchor wide
  have small (z) (hz : z ∈ sweptRegion F a b l r) (i)
      (hi : z ∈ (d.sectionTile (tile i)).closedTile) : (tile i).inclination ≤ δ / 2 :=
    (min_le_iff.mp (((h z hz).2 i hi).trans low)).resolve_right (by linarith)
  let w := windowDensity tile ∘ d.physical
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have nb : 0 ≤ B := swept_nonneg F nw a b lr
  have nd : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => norm_nonneg _)) (mul_nonneg ha.le nb)
  obtain ⟨cv, grad, _⟩ := flow tile hd hp hs' d
  have vel : windowCost F a b l r v ≤ J * B :=
    cost_from_density F ab lr cv cw (fun p _ => (grad p).trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hj.le))
  have cf := (window_source_regular hd hp hs d).1
  have source : windowCost F a b l r (windowSource tile δ d) ≤ C * D * B := by
    refine cost_from_density F ab lr cf cw ?_
    intro p hmem
    apply (src tile hd hp hs d p).trans
    have sig : |signedField tile δ (d.physical p)| ≤ D :=
      (Complex.abs_re_le_norm _).trans (h p hmem).1
    exact mul_le_mul (mul_le_mul (by unfold C; linarith : Q ≤ C) sig (abs_nonneg _) hc.le)
      (wasteAt_le_windowDensity _ _) (wasteAt_nonneg ..) (mul_nonneg hc.le nd)
  refine ⟨vel.trans (mul_le_mul_of_nonneg_right (show J ≤ C by unfold C; linarith) nb),
    source, ?_⟩
  apply (residual tile hd hp hs d F ab time anchor wide small t ht).trans
  change R * B + 4 * windowCost F a b l r v ≤ C * B
  unfold C
  linarith only [vel, mul_nonneg hj.le nb, mul_nonneg hq.le nb]

/-- The tile, edge and Jacobian costs have all been absorbed into B.
The free intercept includes the full drift along the left wall. -/
theorem packing_window :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → l + 2 ≤ r →
      t₀ ∈ Icc l r → (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) →
      let B := Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      let D := 2 * anchorTilt tile δ d a b t₀ + A * B
      D ≤ δ / 2 → ∀ t ∈ Icc l r, ∀ {c : ℂ}, ‖c‖ = 1 → ∀ s : ℝ,
      ∃ c' : ℂ, ‖c'‖ = 1 ∧
        (∫ x in Icc (F.position t a) (F.position t b),
          sectionError (phaseSection tile d t) c' s x) ≤
        (∫ x in Icc a b, sectionError (phaseSection tile d t₀) c s x) +
          C * B * (3 + 2 * Real.pi * (b - a) * (D + |s|)) := by
  obtain ⟨C, A, hc, ha, costs⟩ := packing_window_costs
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨C, A, hc, ha, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab time anchor wide B D low t ht c hnorm s
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv := (flow tile hd hp hs' d).1
  have cf := (window_source_regular hd hp hs d).1
  obtain ⟨vel, source, residual⟩ := costs tile hd hp hs d F ab time anchor wide low t ht
  have cmp := window_transport F cv cf ab anchor ht
    (measurable_phaseSection hd d t₀) (norm_phaseSection tile d t₀)
    (measurable_phaseSection hd d t) (norm_phaseSection tile d t) hnorm s
  refine ⟨_, (norm_drifted c s _ _).trans hnorm, window_budget (sub_nonneg.mpr ab)
    vel source residual cmp⟩

end SquarePacking.WastedSpace.SharpWaste
