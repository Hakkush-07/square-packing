module

public import SquarePacking.Deficiency.WallEndpoints.Paths
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transporting a measurable set of paired points

The initial heights can be shifted in either direction. Only the
selected labels at the two ends need distortion control. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Spans

variable {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ} {l r y δ p u : ℝ}
    {F : TransverseFlow v l} {D : ℝ → ℝ} {d : TransportDirection} {S : Set Point}

/-- Push forward any restriction on the time-height plane, including
the joint band restriction on the two measured tilts. -/
theorem shift_marginal (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (ms : MeasurableSet S) (h : ℝ)
    (good : ∀ z ∈ S, z.1 ∈ Icc l r ∧ Safe F D y p u (p * u) (z.2 + h)) :
    (volume.restrict S).map (flight F y (fun z => z + h)) ≤
      ENNReal.ofReal (1 + 4 * u) • volume := by
  let X := flight F y (fun z => z + h)
  have mx : Measurable X := flight_measurable hv (measurable_id'.add_const _)
  suffices push : ∀ q : Point → ℝ≥0∞, Measurable q →
      (∫⁻ z in S, q (X z)) ≤ ENNReal.ofReal (1 + 4 * u) * ∫⁻ z, q z by
    refine Measure.le_iff.mpr fun A ma => ?_
    have use := push (A.indicator fun _ => 1) (measurable_const.indicator ma)
    rw [← lintegral_map (measurable_const.indicator ma) mx,
      lintegral_indicator ma, setLIntegral_const, one_mul, lintegral_indicator ma,
      setLIntegral_const, one_mul] at use
    exact use
  intro q mq
  have m : Measurable (fun z => q (X z)) := mq.comp mx
  rw [← lintegral_indicator ms, Measure.volume_eq_prod,
    lintegral_prod _ (m.indicator ms).aemeasurable, lintegral_prod _ mq.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  let G := {z : ℝ | (t, z - h) ∈ S}
  have mg : MeasurableSet G :=
    (measurable_const.prodMk (measurable_id'.sub_const h)) ms
  by_cases ht : t ∈ Icc l r
  · have safe (z : ℝ) (hz : z ∈ G) : Safe F D y p u (p * u) z := by
      simpa using (good (t, z - h) hz).2
    have b := safe_marginal budget hv hy mg safe pu.le su ht (fun z => q (t, z))
    rw [← lintegral_indicator mg, ← lintegral_add_right_eq_self
      (G.indicator (fun z => q (t, move F y t z))) h] at b
    apply le_trans _ b
    apply lintegral_mono
    intro z
    dsimp only
    have same : z + h ∈ G ↔ (t, z) ∈ S := by simp [G]
    by_cases mem : (t, z) ∈ S
    · rw [indicator_of_mem mem, indicator_of_mem (same.mpr mem)]
      exact le_rfl
    rw [indicator_of_notMem mem]
    exact zero_le
  have off (z : ℝ) : (t, z) ∉ S := fun hz => ht (good _ hz).1
  simp [indicator_of_notMem (off _)]

end SquarePacking.Deficiency.WallEndpoints
