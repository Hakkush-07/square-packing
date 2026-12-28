module

public import SquarePacking.WastedSpace.SharpWaste.RowTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integration with two controlled marginals

The two heights may be dependent, and the exceptional set need not
have a measurable selector of witnesses. Nonnegative integrals also
cover pair measures whose total mass is not bounded in advance.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {μ : Measure (Point × Point)} {A : ℝ≥0∞}

private theorem marginal_charge {f : Point → ℝ≥0∞} (hf : AEMeasurable f)
    {p : Point × Point → Point} (hp : Measurable p) (dom : μ.map p ≤ A • volume) :
    AEMeasurable (fun z => f (p z)) μ ∧
    (∫⁻ z, f (p z) ∂μ) ≤ A * ∫⁻ z, f z := by
  have h := hf.mono_ac ((Measure.absolutelyContinuous_of_le dom).trans
    Measure.smul_absolutelyContinuous)
  refine ⟨h.comp_measurable hp, ?_⟩
  rw [← lintegral_map' h hp.aemeasurable]
  exact (lintegral_mono' dom (le_refl f)).trans_eq (lintegral_smul_measure A f)

/-- Charge each retained pair at its two endpoints and use the whole band
width on a discarded pair. No independence of the two points is required. -/
theorem two_marginals (left : μ.map Prod.fst ≤ A • volume)
    (right : μ.map Prod.snd ≤ A • volume)
    {S : Set Point} (ms : MeasurableSet S) {D : Point → ℝ} (ii : Integrable D)
    (nn : ∀ z, 0 ≤ D z) {g : Point → ℝ} {B : ℝ}
    (bounds : ∀ᵐ z ∂μ, |g z.1 - g z.2| ≤ B ∧
      (z.1 ∉ S → z.2 ∉ S → |g z.1 - g z.2| ≤ D z.1 + D z.2)) :
    (∫⁻ z, ENNReal.ofReal |g z.1 - g z.2| ∂μ) ≤
      2 * A * (ENNReal.ofReal (∫ z, D z) + ENNReal.ofReal B * volume S) := by
  let f := fun z => ENNReal.ofReal (D z) + S.indicator (fun _ => ENNReal.ofReal B) z
  have im : Measurable (S.indicator (fun _ => ENNReal.ofReal B)) :=
    measurable_const.indicator ms
  have mf : AEMeasurable f := ii.aemeasurable.ennreal_ofReal.add im.aemeasurable
  obtain ⟨ml, bl⟩ := marginal_charge mf measurable_fst left
  obtain ⟨_, br⟩ := marginal_charge mf measurable_snd right
  have bad (z) (h : z ∈ S) : ENNReal.ofReal B ≤ f z := by
    unfold f
    rw [indicator_of_mem h]
    exact le_add_self
  calc
    _ ≤ ∫⁻ z, f z.1 + f z.2 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [bounds] with z hz
      by_cases hl : z.1 ∈ S
      · exact (ENNReal.ofReal_le_ofReal hz.1).trans ((bad _ hl).trans le_self_add)
      by_cases hr : z.2 ∈ S
      · exact (ENNReal.ofReal_le_ofReal hz.1).trans ((bad _ hr).trans le_add_self)
      apply (ENNReal.ofReal_le_ofReal (hz.2 hl hr)).trans
      rw [ENNReal.ofReal_add (nn _) (nn _)]
      exact add_le_add le_self_add le_self_add
    _ ≤ A * (∫⁻ z, f z) + A * (∫⁻ z, f z) := by
      rw [lintegral_add_left' ml]
      exact add_le_add bl br
    _ = _ := by
      rw [← two_mul, ← mul_assoc]
      unfold f
      rw [lintegral_add_right' _ im.aemeasurable, lintegral_indicator ms, setLIntegral_const,
        ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ nn)]

end SquarePacking.WastedSpace.SharpWaste
