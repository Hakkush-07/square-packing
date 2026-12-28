module

public import SquarePacking.WastedSpace.Transition.Wrapped
public import SquarePacking.WastedSpace.SharpWaste.LineEnergy
import Mathlib.Tactic.Linarith

/-! # Comparing wrapped lines with the squared inclination on the actual tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {n : ℕ} {L τ : ℝ}

/-- Uncapped absolute inclination. It vanishes outside tile interiors. -/
def actualTilt (P : Packing (Fin n) L L) :=
  P.weightDensity (fun i => (P.tile i).inclination)

/-- Lines where the integral of the squared inclination is less than one. -/
def lowLines (P : Packing (Fin n) L L) (d : TransportDirection) :=
  {x ∈ Icc 0 L | lineEnergy d (actualTilt P) x < 1}

theorem measurable_actualTilt (P : Packing (Fin n) L L) : Measurable (actualTilt P) :=
  P.measurable_weightDensity _

theorem measurable_lowLines (P : Packing (Fin n) L L) (d : TransportDirection) :
    MeasurableSet (lowLines P d) :=
  measurableSet_Icc.inter (measurableSet_lt
    (measurable_lineMass d (((measurable_actualTilt P).pow_const 2).ennreal_ofReal))
      measurable_const)

theorem missed_zero (P : Packing (Fin n) L L) (τ : ℝ) :
    missedTilt P τ (actualTilt P) = 0 := by
  have le : cappedTilt P τ ≤ actualTilt P :=
    P.weightDensity_mono (fun _ => min_le_left ..)
  have eq : (fun p => ENNReal.ofReal (cappedTilt P τ p - actualTilt P p)) = fun _ => 0 :=
    funext fun p => ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le p))
  rw [missedTilt, eq, lintegral_zero]

theorem low_speed (P : Packing (Fin n) L L) (d : TransportDirection)
    (ht : 0 < τ) (hs : τ ≤ 1 / 2) {x : ℝ} (hx : x ∈ lowLines P d) :
    lineLoss P.pinwheelCompletion d τ x ≤ ENNReal.ofReal (4 / 7) +
      lineMass d (speedError P τ (actualTilt P)) x := by
  let g := actualTilt P
  have den : 0 < 2 - τ ^ 2 := one_pos.trans_le (one_le_denominator ht.le hs)
  have hm : lineMass d (fun p => ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2))) x ≤
      ENNReal.ofReal (4 / 7) := by
    unfold lineMass
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr den.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right hx.2.le _).trans
    rw [mul_one]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ den).mpr (by nlinarith))
  apply le_trans _ (add_le_add hm le_rfl)
  have m : Measurable (fun t : ℝ => ENNReal.ofReal (g (d.physical (x,t)) ^ 2 / (2 - τ ^ 2))) :=
    ((((measurable_actualTilt P).comp (d.physical.continuous.measurable.comp
      (measurable_const.prodMk measurable_id))).pow_const 2).div_const _).ennreal_ofReal
  unfold lineLoss lineMass
  rw [← lintegral_add_left m]
  exact lintegral_mono (fun _ => le_add_tsub)

/-- Any line counted as wrapped by the phase but unwrapped by actual
inclinations pays a fixed amount in defect or in speed comparison error. -/
private theorem discrepancy {r s x : ℝ}
    (P : Packing (Fin n) L L) (d : TransportDirection) (hl : 0 ≤ L) (hr : r ≤ 1 / 4)
    (ht : 0 < τ) (hu : τ ≤ 1 / 2) (hs : s < 0) (hx : x ∈ lowLines P d)
    (high : 1 / 2 ≤ sectionLoss (gridPhaseRate d P.pinwheelCompletion τ) s L x) :
    ENNReal.ofReal (1 / 12) ≤
      defect r (sectionLoss (gridPhaseRate d P.pinwheelCompletion τ) s L x) +
        lineMass d (speedError P τ (actualTilt P)) x := by
  let J := sectionLoss (gridPhaseRate d P.pinwheelCompletion τ) s L x
  change 1 / 2 ≤ J at high
  by_cases small : J ≤ 2 / 3
  · apply le_add_right
    apply ENNReal.ofReal_le_ofReal
    exact le_min (by linarith) (by linarith)
  apply le_add_left
  let f := gridPhaseSpeed P.pinwheelCompletion τ
  have dis := P.pinwheelCompletion_disjoint hl hl
  have cf : Continuous (fun t => f (d.physical (x,t))) :=
    ((contDiff_gridPhaseSpeed _ dis ht.le).continuous.comp d.physical.continuous).comp
      (continuous_const.prodMk continuous_id)
  have sJ : ENNReal.ofReal J ≤ lineLoss P.pinwheelCompletion d τ x := by
    have eq : J = ∫ t in Icc s L, f (d.physical (x,t)) := by
      dsimp only [J, sectionLoss, gridPhaseRate, f]
      rw [intervalIntegral.integral_of_le (hs.le.trans hl), integral_neg, neg_neg,
        integral_Icc_eq_integral_Ioc]
    rw [eq, ofReal_integral_eq_lintegral_ofReal cf.integrableOn_Icc
      (ae_of_all _ (fun _ => (gridPhaseSpeed_mem _ dis ht.le _).1))]
    exact setLIntegral_le_lintegral _ _
  have e := tsub_le_iff_right.mpr ((sJ.trans (low_speed P d ht hu hx)).trans_eq (add_comm ..))
  rw [← ENNReal.ofReal_sub _ (by norm_num)] at e
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans e

/-- Only one direction of comparison is needed. False positives in the
phase test can cost slit width. False negatives only add usable width. -/
theorem physical_width :
    ∃ H > (0 : ℝ), ∀ {n : ℕ} {L τ r s B : ℝ} (P : Packing (Fin n) L L)
    (d : TransportDirection), 0 ≤ L → r ≤ 1 / 4 → 0 < τ → τ ≤ 1 / 2 → s < 0 → 0 ≤ B →
    let J := sectionLoss (gridPhaseRate d P.pinwheelCompletion τ) s L
    (∫⁻ x in Icc 0 L, defect r (J x)) ≤ ENNReal.ofReal B →
    volume.real (lowLines P d) ≤ volume.real (unwrapped J L) + 12 * (B + H * τ * P.waste) := by
  obtain ⟨H,ph,err⟩ := exists_speedError_bound
  refine ⟨H,ph,?_⟩
  intro n L τ r s B P d hl hr ht hu hs hb J loss
  have hq : ContDiff ℝ 1 (gridPhaseRate d P.pinwheelCompletion τ) :=
    (contDiff_gridPhaseRate d _ (P.pinwheelCompletion_disjoint hl hl) ht.le).of_le (by simp)
  let S := lowLines P d \ unwrapped J L
  have ms : MeasurableSet S := (measurable_lowLines P d).diff
    (measurable_unwrapped (continuous_loss hq (hs.le.trans hl)) _)
  have sub : S ⊆ Icc 0 L := fun _ h => h.1.1
  have fin := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub (μ := volume))
  have nn := P.waste_nonneg hl hl
  have m := measurable_speedError P hl ht.le (measurable_actualTilt P)
  have fee := err P hl ht hu (measurable_actualTilt P)
  rw [missed_zero, mul_zero, add_zero] at fee
  have cost : (∫⁻ _ in S, ENNReal.ofReal (1 / 12)) ≤
      ENNReal.ofReal (B + H * τ * P.waste) := by
    apply (setLIntegral_mono' ms (fun x hx => discrepancy P d hl hr ht hu hs hx.1
      (le_of_not_gt (fun h => hx.2 ⟨hx.1.1,h⟩)))).trans
    rw [lintegral_add_right _ (measurable_lineMass d m), ENNReal.ofReal_add hb (by positivity)]
    refine add_le_add ((lintegral_mono_set sub).trans loss)
      ((setLIntegral_le_lintegral S _).trans ?_)
    rwa [lintegral_lineMass d m]
  rw [setLIntegral_const] at cost
  have cap := ENNReal.toReal_mono ENNReal.ofReal_ne_top cost
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at cap
  have keep : unwrapped J L ⊆ Icc 0 L := fun _ h => h.1
  have cover : lowLines P d ⊆ unwrapped J L ∪ S := by
    intro x h
    exact or_iff_not_imp_left.mpr (fun a => ⟨h,a⟩)
  apply (measureReal_mono cover (ne_top_of_le_ne_top measure_Icc_lt_top.ne
    (measure_mono (union_subset keep sub)))).trans
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (by linarith only [cap]))

end SquarePacking.WastedSpace.Transition
