module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameLock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A phase estimate with area hypotheses only for the geometric errors -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι}
    {a b l u t h ε v c p : ℝ} {B : Set Point}

theorem rectangle_area (ab : a ≤ b) (lu : l ≤ u) :
    volume.real (Icc a b ×ˢ Icc l u) = (b - a) * (u - l) := by
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr ab),max_eq_left (sub_nonneg.mpr lu)]

/-- Enlarge the point exception by the exceptional columns only once. -/
theorem FrameBudget.exception (f : FrameBudget q H a b l u t h ε B)
    {X : Set ℝ} (size : volume X ≤ ENNReal.ofReal (4 * (ε * (b - a)))) :
    volume.real (B ∪ X ×ˢ Icc l u) ≤ 5 * ε * ((b - a) * (u - l)) := by
  have ne := f.tol.le
  have nw := f.width.le
  have nh := f.height.le
  apply le_trans (measureReal_union_le B (X ×ˢ Icc l u))
  have prod : volume.real (X ×ˢ Icc l u) = volume.real X * (u - l) := by
    rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,max_eq_left nh]
  rw [prod]
  have small : ε ^ 2 ≤ ε := by nlinarith [f.small]
  have bnd := (hole_bound (by positivity) f.bad).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small nw) nh)
  exact (add_le_add bnd (mul_le_mul_of_nonneg_right (hole_bound (by positivity) size)
    nh)).trans_eq (by ring)

theorem phase_area {g : Point → ℂ} {Q E : Set Point} {w : ℂ} {r : ℝ}
    (fe : volume E ≠ ∞) (fin : volume Q ≠ ∞) (me : MeasurableSet E) (nr : 0 ≤ r)
    (unit : ∀ z, ‖g z‖ = 1) (ref : ‖w‖ = 1)
    (near : ∀ z ∈ Q, z ∉ E → ‖g z - w‖ ≤ r) (mq : MeasurableSet Q) :
    (∫ z in Q, ‖g z - w‖) ≤ r * volume.real Q + 2 * volume.real E := by
  have c : IntegrableOn (fun _ => r) Q := integrableOn_const fin
  have i : IntegrableOn (E.indicator fun _ => (2 : ℝ)) Q :=
    (integrableOn_const fin).indicator me
  have cost : (∫ z in Q, ‖g z - w‖) ≤ ∫ z in Q, r + E.indicator (fun _ => (2 : ℝ)) z := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (c.add i)
    filter_upwards [ae_restrict_mem mq] with z hz
    simp only [Pi.add_apply]
    by_cases bad : z ∈ E
    · rw [indicator_of_mem bad]
      exact (norm_sub_le ..).trans (by rw [unit,ref]; linarith)
    rw [indicator_of_notMem bad,add_zero]
    exact near z hz bad
  rw [integral_add c i,setIntegral_const,setIntegral_indicator me,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_comm _ r,mul_comm _ (2 : ℝ)] at cost
  apply cost.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right fe)
    (by norm_num))

/-- A single high-frame rectangle, for either sign of the tilt.
The exceptional area, enlarged waste and horizontal comparison
suffice. There are no hypotheses on sampled lines or tile counts. -/
theorem FrameBudget.mean [Finite ι] (f : FrameBudget q H a b l u t h ε B)
    (dis : Pairwise fun i m => Disjoint (q i).openTile (q m).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (nv : 0 ≤ v) (angle : v * h ≤ 2) (hp : p ≠ 0) (per : h = |1 / (2 * p)|)
    (flat : HorizontalTest q a b l u c p h ε B) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∫ z in Icc a b ×ˢ Icc l u, ‖axialPhase q z - w‖) ≤
      16483 * ε * ((b - a) * (u - l)) := by
  obtain ⟨w,ref,X,mx,cx,close⟩ := f.lock dis high low nv angle hp per flat
  have pe := f.tol
  refine ⟨w,ref,?_⟩
  have near (z) (hz : z ∈ Icc a b ×ˢ Icc l u) (ok : z ∉ B ∪ X ×ˢ Icc l u) :=
    close z hz (fun hx => ok (.inr ⟨hx,hz.2⟩)) (fun hb => ok (.inl hb))
  have fe : volume (B ∪ X ×ˢ Icc l u) ≠ ∞ := by
    refine (measure_union_lt_top (f.bad.trans_lt ENNReal.ofReal_lt_top) ?_).ne
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_lt_top (cx.trans_lt ENNReal.ofReal_lt_top) measure_Icc_lt_top
  have err := phase_area fe (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    (f.measurable.union (mx.prod measurableSet_Icc)) (by positivity)
    (norm_axialPhase q) ref near (measurableSet_Icc.prod measurableSet_Icc)
  rw [rectangle_area (sub_nonneg.mp f.width.le) (sub_nonneg.mp f.height.le)] at err
  linarith only [err,f.exception cx]

end SquarePacking.WastedSpace.SharpWaste.Gap
