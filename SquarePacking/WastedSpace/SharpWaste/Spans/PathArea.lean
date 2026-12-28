module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LaunchMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area marginals of a span

Write the integration variable in the order (time, sampled height).
A starting map sends the height to either of the two initial points.
The plane is always measured in the coordinates of the sampled line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

def pathMeasure (I G : Set ℝ) : Measure Point :=
  (volume.restrict I).prod (volume.restrict G)

instance pathMeasureSFinite (I G : Set ℝ) : SFinite (pathMeasure I G) := by
  unfold pathMeasure
  infer_instance

def flight {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s) (y : ℝ)
    (Y : ℝ → ℝ) (p : Point) : Point := (p.1,move F y p.1 (Y p.2))

theorem flight_measurable {v : Point → ℝ} {s y : ℝ} {F : TransverseFlow v s}
    {Y : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (my : Measurable Y) :
    Measurable (flight F y Y) := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label hv p).continuousAt
  exact measurable_fst.prodMk (F.continuous_position.measurable.comp
    (measurable_fst.prodMk (c.measurable.comp ((my.comp measurable_snd).prodMk
      measurable_const))))

theorem path_mem {I G : Set ℝ} (mi : MeasurableSet I) (mg : MeasurableSet G) :
    ∀ᵐ z ∂pathMeasure I G, z.1 ∈ I ∧ z.2 ∈ G := by
  rw [pathMeasure,Measure.prod_restrict]
  exact ae_restrict_mem (mi.prod mg)

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {Y : ℝ → ℝ} {I : Set ℝ}

theorem PathData.area (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap Y G p) (hy : y ∈ Icc s r) (nn : 0 ≤ H)
    (mi : MeasurableSet I) (sub : I ⊆ Icc s r) {q : Point → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z, q (flight f.flow y Y z) ∂pathMeasure I G) ≤
      ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, q z := by
  rw [pathMeasure,lintegral_prod _ (show Measurable (fun z => q (flight f.flow y Y z))
    from mq.comp (flight_measurable data.smooth start.measurable)).aemeasurable,
    Measure.volume_eq_prod,lintegral_prod _ mq.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (setLIntegral_le_lintegral I _)
  exact setLIntegral_mono' mi fun t ht => data.marginal start hy nn (sub ht)
    (mq.comp (measurable_const.prodMk measurable_id'))

theorem PathData.map_le (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap Y G p) (hy : y ∈ Icc s r) (nn : 0 ≤ H)
    (mi : MeasurableSet I) (sub : I ⊆ Icc s r) :
    (pathMeasure I G).map (flight f.flow y Y) ≤ ENNReal.ofReal (1 + 4 * H) • volume := by
  refine Measure.le_iff.mpr fun X mx => ?_
  have b := data.area start hy nn mi sub (q := X.indicator fun _ => 1)
    (measurable_const.indicator mx)
  rw [← lintegral_map (measurable_const.indicator mx) (flight_measurable data.smooth
    start.measurable),lintegral_indicator mx,setLIntegral_const,one_mul,
    lintegral_indicator mx,setLIntegral_const,one_mul] at b
  exact b

end SquarePacking.WastedSpace.SharpWaste.Spans
