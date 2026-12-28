module

public import SquarePacking.WastedSpace.SharpWaste.SectionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One real error for every target time

Truncate the phase charge at the diameter before converting it to
a real number. This preserves the pointwise statement even on the
exceptional null set where the extended integral may be infinite.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem path_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ l r : ℝ} (F : TransverseFlow v t₀), t₀ ∈ Icc l r →
      ∀ {G : Set ℝ}, MeasurableSet G →
      (∀ y ∈ G, ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y) →
      (∀ y ∈ G, ∀ t ∈ Icc l r, ∀ i, F.sectionPath y t ∈ (d.sectionTile (tile i)).closedTile →
        (tile i).inclination ≤ δ / 2) →
      ∀ {U : Set Point}, MeasurableSet U → volume U ≠ ⊤ →
      (∀ y ∈ G, ∀ t ∈ Icc l r, disk (F.sectionPath y t) 10 ∩ sectionHoles tile d ⊆ U) →
      ∃ R : ℝ → ℝ, Measurable R ∧ Integrable R ∧ (∀ y, 0 ≤ R y) ∧
        (∫ y, R y) ≤ C * volume.real U ∧ ∀ y ∈ G, ∀ t ∈ Icc l r,
          pathResidual (phaseSection tile d t₀) (phaseSection tile d t)
            (F.position t) (sourceIntegral F t (windowSource tile δ d)) y ≤ R y := by
  obtain ⟨C, hc, residual⟩ := packing_residual
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ι tile hd δ hp hs d v t₀ l r F anchor G mg jac small U mu fin buf
  obtain ⟨D, md, mass, bound⟩ := residual tile hd hp hs d F mg jac small mu buf
  let A := fun y => min (D y) 2
  have ma : Measurable A := md.min measurable_const
  have fa (y) : A y ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right ..)
  have cost : (∫⁻ y, A y) ≤ C * volume U :=
    (lintegral_mono (fun y => min_le_left (D y) 2)).trans mass
  have cf := ENNReal.mul_ne_top hc fin
  refine ⟨fun y => (A y).toReal, ma.ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top ma.aemeasurable (ne_top_of_le_ne_top cf cost),
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [integral_toReal ma.aemeasurable (ae_of_all _ fun y => (fa y).lt_top),
      measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono cf cost
  intro y hy t ht
  have eq (s) (h : s ∈ Icc l r) := phase_agreement hd (d := d) (p := F.sectionPath y s)
    (fun i hi => (small y hy s h i hi).trans (by linarith))
  have step := bound y hy t₀ anchor t ht
  dsimp only [correctedPhase] at step
  rw [eq t ht, eq t₀ anchor, intervalIntegral.integral_same, gridPhase_zero, mul_one,
    ← ofReal_norm] at step
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fa y)]
  apply le_min
  · simpa only [pathResidual, sourceIntegral, TransverseFlow.sectionPath, F.initial] using step
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le ..).trans
    (by norm_num [norm_mul, norm_phaseSection]))

end SquarePacking.WastedSpace.SharpWaste
