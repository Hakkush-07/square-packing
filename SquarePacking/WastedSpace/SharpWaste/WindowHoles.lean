module

public import SquarePacking.WastedSpace.SharpWaste.WindowBuffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the whole buffer to the swept integral

Exchange the center of a disk and the hole point. The area estimate
does not require either the tube or its boundary to be smooth.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem disk_exchange (S H : Set Point) (r : ℝ) :
    (∫⁻ x in H, localWaste S r x) = ∫⁻ z in S, localWaste H r z := by
  let f := fun x z : Point => (disk x r).indicator (fun _ => (1 : ℝ≥0∞)) z
  have mf : Measurable (Function.uncurry f) := by
    let e := Complex.equivRealProdCLM.symm
    have hm : MeasurableSet {p : Point × Point | dist (e p.2) (e p.1) < r} :=
      (isOpen_lt ((e.continuous.comp continuous_snd).dist (e.continuous.comp continuous_fst))
        continuous_const).measurableSet
    exact Measurable.ite hm measurable_const measurable_const
  have eq (U : Set Point) (x : Point) : localWaste U r x = ∫⁻ z in U, f x z := by
    unfold f
    rw [lintegral_indicator (measurableSet_disk x r)]
    simp [localWaste, Measure.restrict_apply, measurableSet_disk]
  simp_rw [eq]
  rw [lintegral_lintegral_swap mf.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro x
  by_cases h : z ∈ disk x r
  · rw [show f x z = 1 from indicator_of_mem h _, show f z x = 1 from
      indicator_of_mem (mem_disk_comm.mp h) _]
  exact (indicator_of_notMem h _).trans
    (indicator_of_notMem (mt mem_disk_comm.mpr h) _).symm

variable {v : Point → ℝ} {t₀ : ℝ}

theorem swept_integral (F : TransverseFlow v t₀)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p)
    {a b l r : ℝ} (ab : a ≤ b) (lr : l ≤ r) :
    (∫⁻ p in sweptRegion F a b l r, ENNReal.ofReal (w p)) =
      ENNReal.ofReal (Restart.swept F w a b l r) := by
  let S := sweptRegion F a b l r
  let f := fun p => ENNReal.ofReal (w p)
  have ms := measurable_sweptRegion F a b l r
  have mf : Measurable (S.indicator f) := cw.measurable.ennreal_ofReal.indicator ms
  rw [Restart.swept, intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal (continuous_swept F cw ab).integrableOn_Icc
    (ae_of_all _ fun _ => integral_nonneg fun _ => nw _)]
  rw [← lintegral_indicator ms, Measure.volume_eq_prod, lintegral_prod_symm _ mf.aemeasurable,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Icc l r
  · rw [indicator_of_mem h]
    have c : Continuous (fun y => w (y, t)) := cw.comp (continuous_id'.prodMk continuous_const)
    rw [ofReal_integral_eq_lintegral_ofReal c.integrableOn_Icc (ae_of_all _ fun _ => nw _),
      ← lintegral_indicator measurableSet_Icc]
    exact lintegral_congr fun y => by
      simp only [S, f, sweptRegion, indicator, mem_ofPred_eq, h, true_and]
  · simp only [indicator, S, sweptRegion, mem_ofPred_eq, h, false_and, ite_false,
      lintegral_zero]

theorem buffered_holes (F : TransverseFlow v t₀) (speed : ∀ p, ‖v p‖ ≤ 1)
    {a b l r : ℝ} (ab : a ≤ b) (time : l + 2 ≤ r)
    (wide : ∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b)
    {H : Set Point} (mh : MeasurableSet H) :
    ∃ U : Set Point, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (Restart.swept F (fun z => (localWaste H 200 z).toReal)
        a b l r) ∧ ∀ z ∈ sweptRegion F a b l r, disk z 60 ∩ H ⊆ U := by
  let S := sweptRegion F a b l r
  let V := {p | 1 ≤ localWaste S 200 p}
  have mv : MeasurableSet V := measurableSet_le measurable_const (measurable_localWaste S _)
  refine ⟨V ∩ H, mv.inter mh, ?_, fun z hz p hp =>
    ⟨buffer_unit F speed time wide hz hp.1, hp.2⟩⟩
  have h := swept_integral F (continuous_hole_charge H 200)
    (fun _ => ENNReal.toReal_nonneg) ab (by linarith : l ≤ r)
  simp_rw [ENNReal.ofReal_toReal (localWaste_ne_top H 200 _)] at h
  rw [← h, ← disk_exchange, ← Measure.restrict_apply mv]
  exact meas_le_lintegral₀ (measurable_localWaste S 200).aemeasurable (fun _ hp => hp)

end SquarePacking.WastedSpace.SharpWaste
