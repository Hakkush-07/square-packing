module

public import SquarePacking.SquareCovering.Sharp.WindowResidual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed phase slope on both sides of a covering anchor -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- Finite form of (4.1). The affine fit is for the actual sum of phases,
including at multiple points. Its constant term can move by any amount.
The error is proportional to the local cost, even when that cost is zero. -/
theorem moving_window :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
      ∀ (d : TransportDirection) {s a b l r : ℝ}
        (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s), a ≤ b → l + 2 ≤ r →
      s ∈ Icc l r → (∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) →
      let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
      let H := 2 * sectionTilt t L δ d a b s + A * B
      H ≤ δ / 4 →
      (∀ z ∈ sweptRegion F a b l r, ‖vector t L δ (d.physical z)‖ ≤ H ∧
        ∀ i, (disk (d.physical z) 4 ∩ (complete t L i).closedTile).Nonempty →
          (complete t L i).inclination ≤ H) ∧
      ∀ u ∈ Icc l r, ∀ {c : ℂ}, ‖c‖ = 1 → ∀ σ : ℝ, ∃ c' : ℂ, ‖c'‖ = 1 ∧
        (∫ x in Icc (F.position u a) (F.position u b), sectionError (tracePhase t L d u) c' σ x) ≤
        (∫ y in Icc a b, sectionError (tracePhase t L d s) c σ y) +
          C * B * (1 + (b - a) * (H + |σ|)) := by
  obtain ⟨K, hk, control⟩ := mass_control
  have j := variation_nonneg
  have pa : 0 < angleFactor K := by unfold angleFactor; positivity
  have nc : 0 ≤ windowFactor K := by
    unfold windowFactor phaseDiameter phaseCap
    positivity
  let C := windowFactor K + 2 * Real.pi * (72 * kernelVariation * K) + 1
  refine ⟨C, angleFactor K, by unfold C; positivity, pa, ?_⟩
  intro n t L δ c hl opt hp small d s a b l r F ab time anchor wide B H cut
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have cap : H ≤ slopeCutoffAngle := by unfold slopeCutoffAngle; linarith [Real.pi_gt_three]
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b
    (anchor.1.trans anchor.2)
  have hh : 0 ≤ H := add_nonneg (mul_nonneg (by norm_num) (sectionTilt_nonneg ..))
    (mul_nonneg pa.le nb)
  have h := control hl c
  have ang := window_angle c hl hk.le h hp hs F ab time anchor wide
  refine ⟨fun z hz => ⟨(ang z hz).1, fun i hi => ?_⟩, ?_⟩
  · have low : min (complete t L i).inclination δ ≤ H := (ang z hz).2 i hi
    exact (min_le_iff.mp low).resolve_right (by linarith)
  obtain ⟨D, ii, cost, bound⟩ := window_residual_cost c hl opt hk.le h hp hs small hh cut F
    ab time anchor wide fun z hz => (ang z hz).1
  intro u hu k nk σ
  have cv := (flow c hl h hp hs d).1
  have fin : volume (F.position u '' Icc a b) ≠ ⊤ := by
    rw [section_image]
    exact measure_Icc_lt_top.ne
  let q := sourceIntegral F u (source t L δ H d)
  have move := transported_fit_bounded F cv u measurableSet_Icc measure_Icc_lt_top.ne fin
    (trace_measurable t L d s) (trace_norm c hl opt d s)
    (trace_measurable t L d u) (trace_norm c hl opt d u) nk σ
    (F.position u a - a) (q a) q ii (bound u hu)
    (fun _ hy => window_drift c hl hk.le h hp hs hh cap F anchor hu hy σ)
  have w := sub_nonneg.mpr ab
  rw [section_image, Real.volume_real_Icc, max_eq_left w, add_assoc] at move
  refine ⟨_, (norm_drifted ..).trans nk, move.trans (add_le_add le_rfl ?_)⟩
  have small₁ : windowFactor K ≤ C := by
    unfold C
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have small₂ : 2 * Real.pi * (72 * kernelVariation * K) ≤ C := by
    unfold C
    exact (le_add_of_nonneg_left nc).trans (le_add_of_nonneg_right zero_le_one)
  rw [mul_add (C * B), mul_one]
  apply add_le_add (cost.trans (mul_le_mul_of_nonneg_right small₁ nb)) _
  calc
    _ = (2 * Real.pi * (72 * kernelVariation * K)) * B * ((b - a) * (H + |σ|)) := by
      unfold B
      ring
    _ ≤ _ := by gcongr

end SquarePacking.SquareCovering.Sharp
