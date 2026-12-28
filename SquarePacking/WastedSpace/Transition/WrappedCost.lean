module

public import SquarePacking.WastedSpace.Transition.LineEnergy
public import SquarePacking.WastedSpace.Transition.PhysicalLines
import SquarePacking.WastedSpace.SharpWaste.Translations
import Mathlib.Tactic.Linarith

/-! # Actual wrapped sections force a positive straight phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {k n : ℕ} {r t L s : ℝ}

def peak (P : Packing (Fin n) L L) (d : TransportDirection) :=
  lineInclination P.pinwheelCompletion (fun z => (d.physical.symm z).1)

theorem peak_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ d : TransportDirection, Integrable (peak P d) ∧ (∫ x, peak P d x) ≤ C * P.waste := by
  obtain ⟨C,hc,lines⟩ := exists_lineInclination_budget.{0}
  refine ⟨C,hc,?_⟩
  intro n L P hl d
  have eq := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ix,iy,b⟩ := lines _ _ (P.pinwheelCompletion_disjoint hl hl) _
    (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted
    (eq.trans_ne ENNReal.ofReal_ne_top)
  rw [eq, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at b
  cases d
  · exact ⟨ix,(le_add_of_nonneg_right
      (integral_nonneg (lineInclination_nonneg _ _))).trans b⟩
  · exact ⟨iy,(le_add_of_nonneg_left
      (integral_nonneg (lineInclination_nonneg _ _))).trans b⟩

/-- The same straight integral is available both as a real phase
and as a nonnegative integral along the section. -/
theorem phase_integral (P : Packing (Fin n) L L) (d : TransportDirection) (hl : 0 ≤ L)
    (ht : 0 ≤ t) (hs : s ≤ 0) (x : ℝ) :
    ENNReal.ofReal (sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L x) =
      ∫⁻ v in Icc s L, ENNReal.ofReal (gridPhaseSpeed P.pinwheelCompletion t
        (d.physical (x,v))) := by
  have dis := P.pinwheelCompletion_disjoint hl hl
  have cf : Continuous (fun v => gridPhaseSpeed P.pinwheelCompletion t (d.physical (x,v))) :=
    ((contDiff_gridPhaseSpeed _ dis ht).continuous.comp d.physical.continuous).comp
      (continuous_const.prodMk continuous_id)
  dsimp only [sectionLoss, gridPhaseRate]
  rw [intervalIntegral.integral_of_le (hs.trans hl), integral_neg, neg_neg,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal cf.integrableOn_Icc
      (ae_of_all _ (fun _ => (gridPhaseSpeed_mem _ dis ht _).1))]

private theorem raw_line :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r t s : ℝ}, 0 ≤ r → 0 < t → t ≤ 1 / 2 → s ≤ 0 →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection) (x : ℝ),
    peak P d x ≤ t →
    let L := (k : ℝ) + r
    let g z := ENNReal.ofReal (C * t * wasteAt P.pinwheelCompletion z)
    lineEnergy d (actualTilt P) x ≤
      2 * (ENNReal.ofReal (sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L x) +
        lineMass d g x) := by
  obtain ⟨C,hc,localCost⟩ := tile_energy
  refine ⟨C,hc,?_⟩
  intro k n r t s hr ht hu hs P d x lo L g
  have hl : 0 ≤ L := by unfold L; positivity
  have mg : Measurable g :=
    (measurable_const.mul (measurable_wasteAt _)).ennreal_ofReal
  have ml : Measurable (fun v => g (d.physical (x,v))) :=
    mg.comp (d.physical.continuous.measurable.comp (measurable_const.prodMk measurable_id))
  rw [phase_integral P d hl ht.le hs, ← lintegral_indicator measurableSet_Icc,
    lineMass, ← lintegral_add_right _ ml, ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro v
  let z := d.physical (x,v)
  dsimp only
  change ENNReal.ofReal (actualTilt P z ^ 2) ≤ _
  by_cases some : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i,hi⟩ := some
    have mem := (P.tile i).openTile_subset_closedTile hi
    have h := inclination_le_lineInclination P.pinwheelCompletion
      (fun z => (d.physical.symm z).1) (i := .inl i) mem
    change (P.tile i).inclination ≤ peak P d (d.physical.symm (d.physical (x,v))).1 at h
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    have board : v ∈ Icc 0 L := by
      have a := P.contained i mem
      cases d
      · exact a.2
      · exact a.1
    rw [actualTilt, P.weightDensity_of_mem _ hi,
      indicator_of_mem (show v ∈ Icc s (k+r) from Icc_subset_Icc hs le_rfl board)]
    exact localCost hr ht hu P i z mem (h.trans lo)
  push Not at some
  rw [actualTilt, P.weightDensity_of_outside _ some, zero_pow (by decide), ENNReal.ofReal_zero]
  exact bot_le

/-- Apart from width O(W/t), every physically wrapped line accumulates
at least a quarter turn. This needs no lower bound on the side excess. -/
theorem wrapped_cost :
    ∃ A > (0 : ℝ), ∀ {k n : ℕ} {r t s : ℝ}, 0 ≤ r → 0 < t → t ≤ 1 / 2 → s ≤ 0 →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
    ∃ m : ℝ → ℝ≥0∞, Measurable m ∧
    (∫⁻ x, m x) ≤ ENNReal.ofReal (A * (P.waste / t)) ∧
    ∀ x, 1 ≤ lineEnergy d (actualTilt P) x →
      sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s (k + r) x < 1 / 4 →
      ENNReal.ofReal (1 / 4) ≤ m x := by
  obtain ⟨C,hc,raw⟩ := raw_line
  obtain ⟨D,hd,maxima⟩ := peak_bound
  let a := (diskArea 10).toReal
  have na : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨D + C * a,by positivity,?_⟩
  intro k n r t s hr ht hu hs P d
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have hn := P.waste_nonneg hl hl
  have dis := P.pinwheelCompletion_disjoint hl hl
  have eq := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ig,area⟩ := integral_wasteAt _ (eq.trans_ne ENNReal.ofReal_ne_top)
  rw [eq, ENNReal.toReal_ofReal hn] at area
  obtain ⟨im,cap⟩ := maxima P hl d
  let g z := C * t * wasteAt P.pinwheelCompletion z
  let h x := peak P d x / t
  have mg : Measurable g := measurable_const.mul (measurable_wasteAt _)
  have mh : Measurable h := (measurable_lineInclination _ dis
    d.physical.symm.continuous.fst).div_const _
  have ng (z) : 0 ≤ g z := mul_nonneg (by positivity) (wasteAt_nonneg ..)
  have nh (x) : 0 ≤ h x := div_nonneg (lineInclination_nonneg _ _ _) ht.le
  let v := lineMass d (fun z => ENNReal.ofReal (g z))
  have mv := measurable_lineMass d mg.ennreal_ofReal
  refine ⟨fun x => ENNReal.ofReal (h x) + v x,mh.ennreal_ofReal.add mv,?_,?_⟩
  · have gh : (∫⁻ z, ENNReal.ofReal (g z)) = ENNReal.ofReal (∫ z, g z) :=
      (ofReal_integral_eq_lintegral_ofReal (f := g) (ig.const_mul _) (ae_of_all _ ng)).symm
    have hh : (∫⁻ x, ENNReal.ofReal (h x)) = ENNReal.ofReal (∫ x, h x) :=
      (ofReal_integral_eq_lintegral_ofReal (f := h) (im.div_const _) (ae_of_all _ nh)).symm
    unfold v
    rw [lintegral_add_right _ mv, lintegral_lineMass d mg.ennreal_ofReal, gh, hh,
      ← ENNReal.ofReal_add (integral_nonneg nh) (integral_nonneg ng)]
    apply ENNReal.ofReal_le_ofReal
    unfold h g
    rw [integral_div, integral_const_mul, area]
    have tw : t * P.waste ≤ P.waste / t := (le_div_iff₀ ht).mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith) hn])
    rw [add_mul, ← mul_div_assoc]
    apply add_le_add (div_le_div_of_nonneg_right cap ht.le)
    unfold a at *
    linarith only [mul_le_mul_of_nonneg_left tw (mul_nonneg hc.le na)]
  intro x wrap small
  rcases le_or_gt (peak P d x) t with lo | high
  · apply le_add_left
    by_contra! light
    let J := sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s (k + r) x
    have bound : 1 ≤ 2 * (ENNReal.ofReal J + v x) := wrap.trans (raw hr ht hu hs P d x lo)
    have fin : v x ≠ ⊤ := (light.trans ENNReal.ofReal_lt_top).ne
    have a := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,fin⟩))
      bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofNat,
      ENNReal.toReal_one, ENNReal.toReal_ofReal'] at a
    have low : (v x).toReal < 1 / 4 := (ENNReal.toReal_lt_of_lt_ofReal light)
    linarith only [a,low,show max J 0 < 1 / 4 from max_lt small (by norm_num)]
  apply le_add_right
  exact ENNReal.ofReal_le_ofReal (by unfold h; rw [le_div_iff₀ ht]; linarith)

end SquarePacking.WastedSpace.Transition
