module

public import SquarePacking.WastedSpace.SharpWaste.Velocity
public import SquarePacking.WastedSpace.SharpWaste.TaperShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the smoothed fields with tile inclinations

Use the plane completion to include the exterior. A single integrable
majorant pays for both errors at every point, including gaps and edges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open scoped ContDiff

variable {ι : Type*} {tile : ι → UnitSquare}

theorem smoothComponent_regular (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) {g : UnitSquare → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ q, |g q| ≤ B) :
    ContDiff ℝ ∞ (smoothComponent tile g) ∧ ∀ p, |smoothComponent tile g p| ≤ B := by
  let f := g ∘ tile
  have bd (i) : |f i| ≤ B := h _
  refine ⟨compact_angleKernel.contDiff_convolution_right _
    (locallyIntegrable_tileField tile hd f hb bd) contDiff_angleKernel, ?_⟩
  intro p
  have i := integrable_angleKernel_sub p
  have w := i.mul_bdd (measurable_tileField tile hd f).aestronglyMeasurable
    (Filter.Eventually.of_forall (abs_tileField_le tile hd f hb bd))
  have eq : smoothComponent tile g p = ∫ x, angleKernel (p - x) * tileField tile f x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [eq]
  apply (abs_integral_le_integral_abs).trans
  apply (integral_mono w.abs (i.mul_const B) (fun x => ?_)).trans_eq
  · rw [integral_mul_const, integral_angleKernel_sub, one_mul]
  · rw [abs_mul, abs_of_nonneg (angleKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_tileField_le tile hd f hb bd x) (angleKernel_nonneg _)

theorem field_regular (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
    Continuous (capField tile δ) ∧ ContDiff ℝ ∞ (capVelocity tile δ) ∧
      ∀ z, ‖capField tile δ z‖ ≤ 2 * δ ∧ |capVelocity tile δ z| ≤ 2 * δ := by
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans
      ((norm_capVector hp hs q).trans_le (min_le_right ..))
  obtain ⟨x, bx⟩ := smoothComponent_regular hd hp.le (abs_signedCap_le hp.le)
  obtain ⟨y, by'⟩ := smoothComponent_regular hd hp.le cross
  obtain ⟨f, bf⟩ := smoothComponent_regular hd (by positivity) (abs_slopeWeight_le hp)
  refine ⟨?_, f, fun z => ⟨(Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (bx z) (by' z)).trans_eq (two_mul δ).symm), bf z⟩⟩
  exact Complex.equivRealProdCLM.symm.continuous.comp (x.continuous.prodMk y.continuous)

theorem velocity_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i p, p ∈ (tile i).closedTile →
        |capVelocity tile δ p - slopeWeight δ (tile i)| ≤ C * wasteAt tile p := by
  obtain ⟨C, hc, est⟩ := exists_component_error (by norm_num : (0 : ℝ) < 40)
  exact ⟨C, hc, fun tile hd δ hp hs => est tile hd hp hs (slopeWeight δ)
    (fun q => (abs_slopeWeight_le hp q).trans (by linarith)) (slopeWeight_lipschitz hp hs)⟩

variable {n : ℕ} {L : ℝ}

theorem cap_on_completion (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {δ : ℝ} (hp : 0 < δ) {z : Point} {i} (hi : z ∈ (P.pinwheelCompletion i).openTile) :
    cappedTilt P δ z = min (P.pinwheelCompletion i).inclination δ := by
  cases i with
  | inl j => exact P.weightDensity_of_mem _ hi
  | inr j =>
    have miss (k) : z ∉ (P.tile k).openTile := fun h =>
      disjoint_left.mp (P.pinwheelCompletion_disjoint hl hl
        (show Sum.inl k ≠ Sum.inr j by simp)) h hi
    have zero : (P.pinwheelCompletion (.inr j)).inclination = 0 :=
      gridSquare_inclination (j.1.gridIndex j.2)
    rw [cappedTilt, P.weightDensity_of_outside _ miss, zero, min_eq_left hp.le]

theorem field_majorant :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      let tile := P.pinwheelCompletion
      ∃ D : Point → ℝ, Integrable D ∧ (∀ z, 0 ≤ D z) ∧ (∫ z, D z) ≤ C * P.waste ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ z,
          |‖capField tile δ z‖ - cappedTilt P δ z| ≤ D z ∧
          |capVelocity tile δ z| ≤ 4 * cappedTilt P δ z + D z := by
  obtain ⟨A, ha, cap⟩ := exists_capField_error
  obtain ⟨B, hb, vel⟩ := velocity_error
  refine ⟨(A + B) * (diskArea 10).toReal + 1, by positivity, ?_⟩
  intro n L P hl tile
  let G := gaps tile
  let D := fun z => (A + B) * wasteAt tile z + G.indicator (fun _ => 1) z
  have hv := P.volume_pinwheelCompletion_uncovered hl
  have hg := volume_pinwheel_gaps P hl
  have he := P.waste_nonneg hl hl
  obtain ⟨iw, m⟩ := integral_wasteAt tile (hv.trans_ne ENNReal.ofReal_ne_top)
  have ip : IntegrableOn (fun _ => (1 : ℝ)) G :=
    integrableOn_const (hg.trans_ne ENNReal.ofReal_ne_top)
  have ii := ip.integrable_indicator (measurable_gaps tile)
  refine ⟨D, (iw.const_mul _).add ii, fun z => add_nonneg
    (mul_nonneg (by positivity) (wasteAt_nonneg ..)) (indicator_nonneg (by intros; norm_num) _),
    ?_, ?_⟩
  · unfold D
    rw [integral_add (iw.const_mul _) ii, integral_const_mul, m,
      integral_indicator (measurable_gaps tile), setIntegral_const, smul_eq_mul,
      measureReal_def, hg, hv, ENNReal.toReal_ofReal he]
    exact le_of_eq (by ring)
  intro δ hp hs z
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hw := wasteAt_nonneg tile z
  unfold D
  by_cases hz : z ∈ G
  · have miss (k) : z ∉ (P.tile k).openTile := fun h => hz (mem_iUnion.mpr ⟨.inl k, h⟩)
    obtain ⟨x, y⟩ := (field_regular hd hp hs).2.2 z
    rw [indicator_of_mem hz, cappedTilt, P.weightDensity_of_outside _ miss,
      sub_zero, abs_of_nonneg (norm_nonneg _)]
    have aux := mul_nonneg (add_pos ha hb).le hw
    constructor <;> linarith [Real.pi_le_four]
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hz)
    have mem := (tile i).openTile_subset_closedTile hi
    have x := (abs_norm_sub_norm_le _ _).trans (cap tile hd hp hs i z mem)
    rw [norm_capVector hp hs] at x
    have y := (abs_sub_abs_le_abs_sub _ _).trans (vel tile hd hp hs i z mem)
    rw [indicator_of_notMem hz, add_zero, cap_on_completion P hl hp hi]
    exact ⟨x.trans (by nlinarith), by
      have t := slopeWeight_le_cap hp hs (tile i)
      change |capVelocity tile δ z| ≤ 4 * min (tile i).inclination δ + _
      linarith only [y, t, mul_nonneg ha.le hw]⟩

end SquarePacking.WastedSpace.SharpWaste
