module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineRate
public import SquarePacking.WastedSpace.SharpWaste.Spans.RealBand
public import SquarePacking.WastedSpace.SharpWaste.Charging.SectionDensity
public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restriction to straight lines

The integral of the broad hole density on a line bounds the local
waste at every point of it. Combined with an amplitude bound, this
keeps the whole line on the real branch of the angle cap and also
controls tiles meeting the four-unit margin.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

private theorem line_waste {ι : Type} {tile : ι → UnitSquare}
    {d : TransportDirection} {x : ℝ} {C : ℝ} (pc : 0 < C)
    (iw : Integrable (fun t => C * windowDensity tile (d.physical (x, t)))) (t : ℝ) :
    C * wasteAt tile (d.physical (x, t)) ≤ ∫ u, C * windowDensity tile (d.physical (x, u)) := by
  let I := Icc t (t + 1)
  have len : volume.real I = 1 := by
    rw [measureReal_def, Real.volume_Icc, add_sub_cancel_left]
    simp
  let b := C * wasteAt tile (d.physical (x, t))
  calc
    _ = ∫ _ in I, b := by rw [setIntegral_const, len, one_smul]
    _ ≤ ∫ u in I, C * windowDensity tile (d.physical (x, u)) := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        iw.integrableOn measurableSet_Icc ?_
      intro u hu
      have near : dist (d.physical (x, t)) (d.physical (x, u)) ≤ 5 := by
        rw [d.physical.dist_map, Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff, abs_le]
        exact ⟨by norm_num, by linarith [hu.2], by linarith [hu.1]⟩
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (localWaste_ne_top _ 200 _)
        (measure_mono (inter_subset_inter ((shift_disk near).1.trans
          (disk_mono _ (by norm_num : (30 : ℝ) ≤ 200))) Subset.rfl))) pc.le
    _ ≤ _ := setIntegral_le_integral iw
      (ae_of_all _ fun _ => mul_nonneg pc.le ENNReal.toReal_nonneg)

private theorem amplitude :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection, ∀ {T : ℝ}, 0 < T →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * P.waste / T) ∧
        ∀ x ∉ U, ∀ t, magnitude P.pinwheelCompletion δ d (x, t) ≤ T := by
  obtain ⟨C, pc, lines⟩ := packing_lines
  refine ⟨C, pc, ?_⟩
  intro n L δ P hl hp hs d T pt
  obtain ⟨w, mw, mass, _, ctrl⟩ := lines P hl hp hs d
  have h : (∫⁻ x, ∫⁻ t, w (x, t)) ≤ ENNReal.ofReal (C * P.waste / T * T) := by
    rw [div_mul_cancel₀ _ pt.ne', ← lintegral_prod _ mw.aemeasurable, ← Measure.volume_eq_prod]
    exact mass
  obtain ⟨U, mu, price, low⟩ := width_markov mw.lintegral_prod_right' pt h
  refine ⟨U, mu, price, ?_⟩
  intro x out t
  have zero : magnitude P.pinwheelCompletion δ d (x, -1) = 0 := by
    rw [magnitude, cap_outside (P := P) hl hp hs d (.inl le_rfl), norm_zero]
  have k := ctrl (-1) t x
  change ENNReal.ofReal |magnitude P.pinwheelCompletion δ d (x, t) -
    magnitude P.pinwheelCompletion δ d (x, -1)| ≤ ∫⁻ u in Set.uIcc (-1) t, w (x, u) at k
  rw [zero, sub_zero, abs_of_nonneg (show 0 ≤ magnitude _ _ _ _ from norm_nonneg _)] at k
  exact (ENNReal.ofReal_le_ofReal_iff pt.le).mp
    (k.trans ((setLIntegral_le_lintegral _ _).trans (low x out)))

/-- At T = K d the discarded width is at most C X / K.
RegularLine gives both the maximum and a bound on the total variation. -/
theorem line_restriction :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ T : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < T → T < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * P.waste / T) ∧
        ∀ x ∉ U, (∃ w, RegularLine (traceLine tile δ d x) w T L) ∧
        ∀ t, let p := d.physical (x, t)
             ‖capField tile δ p‖ = |signedField tile δ p| ∧ ‖capField tile δ p‖ ≤ T ∧
             ∀ i, (disk p 4 ∩ (tile i).closedTile).Nonempty → (tile i).inclination ≤ T := by
  obtain ⟨A, pa, grad⟩ := directional_gradients
  obtain ⟨B, pb, realBand⟩ := scalar_band
  obtain ⟨N, pn, near⟩ := exists_near_capField_error
  obtain ⟨K, pk, size⟩ := amplitude
  let C := A + B + N
  have pc : 0 < C := by unfold C; positivity
  let c := C * (diskArea 200).toReal
  have nc : 0 ≤ c := mul_nonneg pc.le ENNReal.toReal_nonneg
  refine ⟨2 * (c + K), by positivity, ?_⟩
  intro n L δ T P hl pt gap hs d tile
  have hp := pt.trans gap
  have nw := P.waste_nonneg hl hl
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨iw, mass⟩ := window_density_mass P hl
  have cont : Continuous (fun z => C * windowDensity tile z) :=
    continuous_const.mul (continuous_hole_charge _ 200)
  have pos (z) : 0 ≤ C * windowDensity tile z := mul_nonneg pc.le ENNReal.toReal_nonneg
  have total : (∫ z, C * windowDensity tile z) ≤ c * P.waste / (T / 2) * (T / 2) := by
    rw [integral_const_mul, mass, div_mul_cancel₀ _ (half_pos pt).ne']
    exact (mul_assoc ..).symm.le
  obtain ⟨U, mu, cu, ok⟩ := line_cuts cont pos (iw.const_mul C) (half_pos pt) total d
  obtain ⟨V, mv, cv, low⟩ := size P hl hp hs d (half_pos pt)
  refine ⟨U ∪ V, mu.union mv, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add cu cv).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro x out
  obtain ⟨ix, bd, _⟩ := ok x (fun h => out (Or.inl h))
  constructor
  · have gt (p) : ‖fderiv ℝ (sectionAngle tile δ (across d)) p‖ ≤
        gradDensity tile (across d) C p :=
      (grad _ hd hp hs _ p).trans (mul_le_mul_of_nonneg_right
        (show A ≤ C by unfold C; linarith) ENNReal.toReal_nonneg)
    have path := d.physical.continuous.comp ((continuous_const (y := x)).prodMk continuous_id')
    exact ⟨_, ⟨(contDiff_signedField tile hd hp).continuous.comp path, cont.comp path, ix,
      fun _ => pos _, bd.trans (by linarith),
      fun t outside => congrArg Complex.re (cap_outside (P := P) hl hp hs d outside x),
      trace_step hd hp d gt x⟩⟩
  intro t p
  have g : ‖capField tile δ p‖ ≤ T / 2 := low x (fun h => out (Or.inr h)) t
  have small (b : ℝ) (le : b ≤ C) : ‖capField tile δ p‖ + b * wasteAt tile p ≤ T := by
    have v := (mul_le_mul_of_nonneg_right le (wasteAt_nonneg tile p)).trans
      ((line_waste pc ix t).trans bd)
    linarith
  refine ⟨realBand _ hd hp hs _ ((small B (by unfold C; linarith)).trans_lt gap),
    g.trans (by linarith), ?_⟩
  intro i hit
  have h := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (near _ hd hp hs i p hit))).1
  rw [norm_capVector hp hs] at h
  exact (min_le_iff.mp (show min (tile i).inclination δ ≤ T by
    linarith only [h, small N (by unfold C; linarith)])).resolve_right gap.not_ge

end SquarePacking.Deficiency.LocalEstimates
