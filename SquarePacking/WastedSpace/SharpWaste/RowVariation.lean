module

public import SquarePacking.WastedSpace.SharpWaste.SlabAverage
public import SquarePacking.WastedSpace.SharpWaste.PackingPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation across a row of starting points

Each point is compared with the same center. A single integral of
the radius-two-hundred density controls the entire interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def rowMass (w : Point → ℝ) (R : ℝ) (p : Point) :=
  ∫ y in rowSpan p.1 R, w (y, p.2)

theorem row_mass {w : Point → ℝ} (mw : Measurable w) (iw : Integrable w)
    {R : ℝ} (pr : 0 < R) :
    Integrable (rowMass w R) ∧ (∫ p, rowMass w R p) = 2 * R * ∫ p, w p := by
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have eq : rowMass w R = fun p => ∫ u, w (p + (u, 0)) ∂μ := by
    ext p
    have e : (fun u => p.1 + u) ⁻¹' rowSpan p.1 R = Icc (-R) R := by
      ext y
      simp [rowSpan, sub_eq_add_neg]
    have h := (measurePreserving_add_left volume p.1).setIntegral_preimage_emb
      (Homeomorph.addLeft p.1).measurableEmbedding (fun x => w (x, p.2)) (rowSpan p.1 R)
    rw [e] at h
    have add (u : ℝ) : p + (u, 0) = (p.1 + u, p.2) := by ext <;> simp
    simpa only [rowMass, μ, add] using h.symm
  obtain ⟨i, mass⟩ := integral_translates μ (d := fun x => (x, 0))
    (measurable_id'.prodMk measurable_const) mw iw
  have length : μ.real univ = 2 * R := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [eq, ← length]
  exact ⟨i, mass⟩

theorem row_variation {f w : Point → ℝ} (cf : ContDiff ℝ 1 f) (cw : Continuous w)
    {A : ℝ} (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ A * w p) {p : Point} {y R : ℝ}
    (pr : 0 < R) (hy : y ∈ rowSpan p.1 R) :
    |f (y, p.2) - f p| ≤ 2 * A * rowMass w R p := by
  let a := p.1 - R
  have cmp (x) (hx : x ∈ rowSpan p.1 R) :
      |f (x, p.2) - f (a, p.2)| ≤ A * rowMass w R p := by
    apply (section_variation cf p.2 hx).trans
    have ct : Continuous (fun u => |transverseDerivative f (u, p.2)|) :=
      ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
    have c : Continuous (fun u => w (u, p.2)) := cw.comp (continuous_id'.prodMk continuous_const)
    rw [rowMass, ← integral_const_mul]
    apply integral_mono ct.integrableOn_Icc (c.integrableOn_Icc.const_mul _)
    intro u
    have h := (fderiv ℝ f (u, p.2)).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
    exact h.trans (grad _)
  apply (abs_sub_le _ (f (a, p.2)) _).trans
  rw [abs_sub_comm _ (f p), mul_assoc, two_mul]
  exact add_le_add (cmp y hy) (cmp p.1 ⟨by linarith, by linarith⟩)

end SquarePacking.WastedSpace.SharpWaste
