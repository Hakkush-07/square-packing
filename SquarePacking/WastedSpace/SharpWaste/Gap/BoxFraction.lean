module

public import SquarePacking.WastedSpace.SharpWaste.BoxCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a local density estimate to one exceptional area -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- A center outside D sees none of S. A center in D outside E sees
at most a fraction δ of its square in S. The exceptional centers cost
only their own area, independently of the radius. -/
theorem box_fraction {S D E : Set Point} {r δ : ℝ}
    (ms : MeasurableSet S) (fs : volume S ≠ ∞)
    (md : MeasurableSet D) (fd : volume D ≠ ∞)
    (me : MeasurableSet E) (fe : volume E ≠ ∞)
    (pr : 0 < r) (nd : 0 ≤ δ)
    (cover : ∀ p ∈ S, box p r ⊆ D)
    (good : ∀ z ∈ D, z ∉ E → volume.real (box z r ∩ S) ≤ δ * (2 * r) ^ 2) :
    volume.real S ≤ δ * volume.real D + volume.real E := by
  let w := S.indicator (fun _ => (1 : ℝ))
  have iw : Integrable w := (integrableOn_const fs).integrable_indicator ms
  obtain ⟨ig,total⟩ := integral_moving_box (measurable_const.indicator ms) iw pr.le
  have eval (z : Point) : (∫ p in box z r, w p) = volume.real (box z r ∩ S) := by
    unfold w
    rw [setIntegral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]
  let a := (2 * r) ^ 2
  have i : Integrable (D.indicator fun _ => δ * a) :=
    (integrableOn_const fd).integrable_indicator md
  have j : Integrable (E.indicator fun _ => a) := (integrableOn_const fe).integrable_indicator me
  have cmp (z : Point) : (∫ p in box z r, w p) ≤
      D.indicator (fun _ => δ * a) z + E.indicator (fun _ => a) z := by
    rw [eval]
    have na : 0 ≤ a := sq_nonneg _
    have nn : 0 ≤ D.indicator (fun _ => δ * a) z :=
      indicator_nonneg (fun _ _ => mul_nonneg nd na) _
    by_cases ze : z ∈ E
    · rw [indicator_of_mem ze]
      exact ((measureReal_mono inter_subset_left (compact_box z r).measure_ne_top).trans_eq
        (area_box z pr.le)).trans (le_add_of_nonneg_left nn)
    rw [indicator_of_notMem ze,add_zero]
    by_cases zd : z ∈ D
    · rw [indicator_of_mem zd]
      exact good z zd ze
    have h : box z r ∩ S = ∅ := eq_empty_of_forall_notMem
      (fun p hp => zd (cover p hp.2 (mem_box_symm hp.1)))
    rw [h,measureReal_empty]
    exact nn
  have bound := integral_mono ig (i.add j) cmp
  simp only [Pi.add_apply] at bound
  rw [total,integral_add i j,integral_indicator md,integral_indicator me,
    setIntegral_const,setIntegral_const] at bound
  simp only [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one] at bound
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * r) ^ 2)
  exact bound.trans_eq (by unfold a; ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
