module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The integrated angle difference on the transported pairs

The vertical segment between the images has length at most three
times the shift. Its contribution is bounded using only the first
marginal, with no Jacobian estimate at intervening points.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {Y : ℝ → ℝ} {I : Set ℝ}

theorem PathData.spacing (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap Y G p) (hy : y ∈ Icc s r) (pp : 0 < p) (px : 1 ≤ x)
    {z : Point} (ht : z.1 ∈ Icc s r) (hz : z.2 ∈ G) :
    let v := (flight f.flow y Y z).2 - (flight f.flow y id z).2
    |v - (Y z.2 - z.2)| ≤ 2 * (p / x) ∧ |v| ≤ 3 * p := by
  intro v
  have near : |Y z.2 - z.2| ≤ p := by
    rcases start.step _ hz with eq|eq
    · exact eq.le
    rw [eq,sub_self,abs_zero]
    exact pp.le
  have small := div_le_self pp.le px
  have h : |v - (Y z.2 - z.2)| ≤ 2 * (p / x) :=
    entry_spacing data.budget data.smooth hy pp small (data.members hz (.inr rfl)).1 near _ ht
  refine ⟨h,?_⟩
  linarith only [h,near,small,abs_sub_abs_le_abs_sub v (Y z.2 - z.2)]

theorem cross_integral {w : Point → ℝ≥0∞} (mw : Measurable w) (np : 0 ≤ p) :
    (∫⁻ z : Point, lineError (w ∘ Prod.swap) (3*p) z.2 z.1) =
      ENNReal.ofReal (6*p) * ∫⁻ z, w z := by
  have m : Measurable (fun z : Point => lineError (w ∘ Prod.swap) (3*p) z.2 z.1) :=
    (line_measurable (mw.comp measurable_swap) _).comp measurable_swap
  rw [Measure.volume_eq_prod,lintegral_prod _ m.aemeasurable]
  simp_rw [line_integral (mw.comp measurable_swap) (by positivity : 0 ≤ 3*p)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_prod _ mw.aemeasurable,
    show 2 * (3 * p) = 6 * p by ring]
  rfl

theorem PathData.angle_difference (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap Y G p) (hy : y ∈ Icc s r) (nn : 0 ≤ H) (pp : 0 < p)
    (px : 1 ≤ x) (mi : MeasurableSet I) (sub : I ⊆ Icc s r)
    {q : Point → ℝ} {w : Point → ℝ≥0∞}
    (mw : Measurable w) (ctrl : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap)) :
    (∫⁻ z, ENNReal.ofReal |q (flight f.flow y Y z) - q (flight f.flow y id z)|
      ∂pathMeasure I G) ≤ ENNReal.ofReal (18 * p) * ∫⁻ z, w z := by
  let A := fun z : Point => lineError (w ∘ Prod.swap) (3*p) z.2 z.1
  have m : Measurable A := (line_measurable (mw.comp measurable_swap) _).comp measurable_swap
  have h := data.area (launch_id data.measurable p) hy nn mi sub m
  unfold A at h
  rw [cross_integral mw pp.le,← mul_assoc,← ENNReal.ofReal_mul (by positivity)] at h
  apply le_trans _ (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (by nlinarith [data.small] : (1 + 4 * H) * (6 * p) ≤ 18 * p)) _))
  apply lintegral_mono_ae
  filter_upwards [path_mem mi data.measurable] with z hz
  exact (ctrl _ _ z.1).trans (in_line (data.spacing start hy pp px (sub hz.1) hz.2).2)

end SquarePacking.WastedSpace.SharpWaste.Spans
