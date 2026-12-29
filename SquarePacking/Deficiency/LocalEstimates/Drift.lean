module

public import SquarePacking.Deficiency.LocalEstimates.Restriction
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
public import SquarePacking.WastedSpace.SharpWaste.FieldMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of replacing a moving line by a straight one

The transverse variation is integrated in a strip about the point on
the observed section. Its cost is independent of the time at which the
path passes that point. The second bound pays for the quadratic error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

/-- The same majorant works for all choices of the observation time. -/
theorem signed_drift :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let f := traceLine tile δ d
      ∃ a : ℝ → ℝ≥0∞, Measurable a ∧
        (∫⁻ x, a x) ≤ ENNReal.ofReal (C * P.waste ^ 2) ∧
        ∀ {s : ℝ} (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s),
          ∀ t y, let x := F.position t y
            (∫⁻ u, ENNReal.ofReal |f (F.position u y) u - f x u|) ≤ a x := by
  obtain ⟨B, pb, travel⟩ := uniform_travel
  obtain ⟨A, pa, grad⟩ := field_gradients
  let c := (diskArea 200).toReal
  have nc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨4 * B * A * (1 + c), by positivity, ?_⟩
  intro n L δ P hl hp hs d tile f
  have hd := P.pinwheelCompletion_disjoint hl hl
  have nw := P.waste_nonneg hl hl
  let D := 2 * (B * P.waste)
  have nd : 0 ≤ D := by unfold D; positivity
  let w := fun z : Point => ENNReal.ofReal (A * windowDensity tile (d.physical z))
  have cw : Continuous (fun z : Point => A * windowDensity tile (d.physical z)) :=
    continuous_const.mul ((continuous_hole_charge _ 200).comp d.physical.continuous)
  have mw : Measurable w := cw.measurable.ennreal_ofReal
  have ctrl := component_controlled d
    ((contDiff_signedField tile hd hp).of_le (by simp))
    (b := fun z => A * windowDensity tile z)
    (fun z => (grad tile hd hp hs z).1.trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pa.le))
  have m := line_measurable mw D
  refine ⟨fun x => ∫⁻ t, lineError w D x t, m.lintegral_prod_right, ?_, ?_⟩
  · obtain ⟨iw, mass⟩ := window_density_mass P hl
    have ii : Integrable (fun z => A * windowDensity tile (d.physical z)) :=
      ((physical_volume d).integrable_comp_of_integrable iw).const_mul A
    have eq := line_total mw nd 0
    simp only [add_zero] at eq
    rw [lintegral_lintegral_swap (f := lineError w D) m.aemeasurable, eq]
    unfold w tile
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun _ =>
      mul_nonneg pa.le ENNReal.toReal_nonneg), integral_const_mul, integral_physical, mass,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 2 * D * (A * (c * P.waste)) ≤ _
    unfold D
    linarith only [show 0 ≤ B * A * P.waste ^ 2 by positivity]
  intro s F t y x
  refine lintegral_mono fun u => (ctrl x (F.position u y) u).trans
    (in_line (w := w) (D := D) (x := x) (y := F.position u y) (t := u) ?_)
  unfold x D
  apply (abs_sub_le _ y _).trans
  rw [abs_sub_comm y, two_mul]
  exact add_le_add (travel P hl hp hs F u y) (travel P hl hp hs F t y)

/-- The full energy of the smoothed field is O(E²), uniformly in the
number of tiles. Smoothing costs just O(E) since the cap is bounded. -/
theorem field_energy :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ E : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → P.waste ≤ E → 1 ≤ E →
      ∀ d : TransportDirection,
      let g := magnitude P.pinwheelCompletion δ d
      let a := fun x => ∫⁻ t, ENNReal.ofReal (g (x, t) ^ 2)
      Measurable a ∧ (∫⁻ x, a x) ≤ ENNReal.ofReal (C * E ^ 2) := by
  obtain ⟨A, pa, energy⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨B, pb, field⟩ := field_majorant
  refine ⟨A + 2 * B, by positivity, ?_⟩
  intro n L δ E P hl hp hs he large d g a
  have nw := P.waste_nonneg hl hl
  obtain ⟨D, iD, nD, price, cmp⟩ := field P hl
  obtain ⟨cf, _, size⟩ := field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs
  let w := fun i => (P.tile i).inclination ^ 2
  let b := fun p => P.weightDensity w p + 2 * D p
  have major (p) : ‖capField P.pinwheelCompletion δ p‖ ^ 2 ≤ b p := by
    have raw : cappedTilt P δ p ^ 2 ≤ P.weightDensity w p := by
      unfold cappedTilt
      by_cases h : ∃ i, p ∈ (P.tile i).openTile
      · obtain ⟨i, hi⟩ := h
        rw [P.weightDensity_of_mem _ hi, P.weightDensity_of_mem _ hi]
        exact pow_le_pow_left₀ (le_min (P.tile i).inclination_nonneg hp.le) (min_le_left ..) 2
      rw [P.weightDensity_of_outside _ (not_exists.mp h),
        P.weightDensity_of_outside _ (not_exists.mp h)]
      norm_num
    let x := ‖capField P.pinwheelCompletion δ p‖
    have nx : 0 ≤ x := norm_nonneg _
    have sx : x ≤ 1 := (size p).1.trans (by linarith [Real.pi_le_four])
    have diff : x - cappedTilt P δ p ≤ D p := (abs_le.mp (cmp hp hs p).1).2
    change x ^ 2 ≤ P.weightDensity w p + 2 * D p
    linarith only [raw, mul_le_mul_of_nonneg_left diff nx,
      mul_le_mul_of_nonneg_right sx (nD p), sq_nonneg (x - cappedTilt P δ p)]
  have ib : Integrable b := (P.integrable_weightDensity w).add (iD.const_mul _)
  have m : Measurable (fun p => ENNReal.ofReal (g p ^ 2)) :=
    ((cf.norm.comp d.physical.continuous).pow 2).measurable.ennreal_ofReal
  refine ⟨m.lintegral_prod_right', ?_⟩
  unfold a
  rw [← lintegral_prod _ m.aemeasurable, ← Measure.volume_eq_prod]
  have it : Integrable (fun p => b (d.physical p)) :=
    (physical_volume d).integrable_comp_of_integrable ib
  apply (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (major (d.physical p)))).trans
  rw [← ofReal_integral_eq_lintegral_ofReal it
    (ae_of_all _ fun p => (sq_nonneg _).trans (major (d.physical p))), integral_physical]
  unfold b
  rw [integral_add (P.integrable_weightDensity w) (iD.const_mul _),
    P.integral_weightDensity, integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  change P.angularEnergy + 2 * (∫ p, D p) ≤ _
  have bound := (energy _ P hl hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ nw he 2) pa.le)
  linarith only [bound, price,
    mul_le_mul_of_nonneg_left (show P.waste ≤ E ^ 2 by nlinarith) pb.le]

end SquarePacking.Deficiency.LocalEstimates
