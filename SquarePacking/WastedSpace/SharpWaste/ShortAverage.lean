module

public import SquarePacking.WastedSpace.SharpWaste.ShortError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a single long trace to short overlapping traces

Integrating the short intervals over their centers pays for the
long error twice, once at each endpoint of a phase comparison.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem short_average {V : Point → ℂ} (mv : Measurable V) (nv : ∀ p, ‖V p‖ = 1)
    {g : Point → ℝ} {z : Point} {r R L κ s : ℝ}
    (pr : 0 < r) (room : r + R ≤ L)
    (near : ∀ x ∈ rowSpan z.1 R, |g (x, z.2) - s| ≤ κ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    rowMass (shortError V g r κ) R z ≤
      4 * r * ∫ x in rowSpan z.1 L, sectionError (fun y => V (y, z.2)) c s x := by
  let H := fun x => V (x, z.2)
  let f := sectionError H c s
  let I := rowSpan z.1 R
  let J := rowSpan z.1 L
  let F := J.indicator f
  have mh : Measurable H := mv.comp (measurable_id'.prodMk measurable_const)
  have nh (x) : ‖H x‖ = 1 := nv _
  have fi (x w) : IntegrableOn f (rowSpan x w) :=
    integrableOn_sectionError mh nh hc s measure_Icc_lt_top.ne
  have mf : Measurable f := (mh.sub (continuous_sectionPhase c s).measurable).norm
  have nj (y) : 0 ≤ F y := indicator_nonneg (fun _ _ => norm_nonneg _) _
  have ij : Integrable F := (fi _ _).integrable_indicator measurableSet_Icc
  have mj : Measurable F := mf.indicator measurableSet_Icc
  have sub : I ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨_, im, cost⟩ := neighborhood_cost mj ij pr
  have nn (x) : 0 ≤ neighborhoodCost F r x := integral_nonneg nj
  have total : (∫ x, F x) = ∫ x in J, f x := integral_indicator measurableSet_Icc
  have cmp : rowMass (shortError V g r κ) R z ≤
      ∫ x in I, neighborhoodCost F r x + 2 * r * F x := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right ..)
      (im.integrableOn.add (ij.integrableOn.const_mul _))
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro x hx
    have inside : rowSpan x r ⊆ J :=
      (span_overlap hx).trans (Icc_subset_Icc (by linarith) (by linarith))
    have eq : neighborhoodCost F r x = ∫ y in rowSpan x r, f y := by
      change (∫ y in rowSpan x r, J.indicator f y) = _
      rw [setIntegral_indicator (show MeasurableSet J from measurableSet_Icc),
        inter_eq_self_of_subset_left inside]
    have mc : ‖traceIntercept V g (x, z.2)‖ = 1 := by
      simp [traceIntercept, nv]
    have ic : IntegrableOn (fun _ => f x + 2 * Real.pi * r * κ) (rowSpan x r) :=
      integrableOn_const measure_Icc_lt_top.ne
    have k := setIntegral_mono_on
      (integrableOn_sectionError mh nh mc (g (x, z.2)) (I := rowSpan x r) measure_Icc_lt_top.ne)
      ((fi x r).add ic) measurableSet_Icc (fun y hy => by
        simpa only [Pi.add_apply, f, H, add_assoc] using
          short_chord V g nv c s (x, z.2) hy (near x hx))
    simp only [Pi.add_apply] at k
    rw [integral_add (fi x r) ic, setIntegral_const, smul_eq_mul, show
      volume.real (rowSpan x r) = _ from length_side x pr.le] at k
    change shortError V g r κ (x, z.2) ≤ neighborhoodCost F r x + 2 * r * F x
    refine max_le ?_ (add_nonneg (nn _) (mul_nonneg (by positivity) (nj _)))
    rw [eq, show F x = f x from indicator_of_mem (sub hx) _]
    change (∫ y in rowSpan x r, sectionError H _ _ y) - _ ≤ _
    linarith only [k]
  apply cmp.trans
  rw [integral_add im.integrableOn (ij.integrableOn.const_mul _), integral_const_mul]
  apply (add_le_add (setIntegral_le_integral im (ae_of_all _ nn))
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral ij (ae_of_all _ nj))
      (by positivity : 0 ≤ 2 * r))).trans_eq
  rw [cost, total]
  change _ = 4 * r * ∫ x in J, f x
  ring

end SquarePacking.WastedSpace.SharpWaste
