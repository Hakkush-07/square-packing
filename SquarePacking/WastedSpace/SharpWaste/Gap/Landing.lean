module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Agreement
public import SquarePacking.WastedSpace.SharpWaste.Gap.WidthCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing neighboring paths at a fixed transverse step
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v g : Point → ℝ} {s A D C : ℝ} {G : TransverseFlow v s}
    {E w : Point → ℝ≥0∞}

/-- Start in transverse section coordinates. Unlike arrival, the second
argument is the physical time coordinate, not a flow label. -/
def land (G : TransverseFlow v s) (h : ℝ) (z : Point) : Point :=
  (move G z.2 (z.2+h) z.1,z.2+h)

theorem land_measurable (G : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (h : ℝ) :
    Measurable (land G h) := by
  have ml : Measurable G.label :=
    (continuous_iff_continuousAt.mpr fun z => (G.hasFDerivAt_label hv z).continuousAt).measurable
  exact (G.continuous_position.measurable.comp
    ((measurable_snd.add_const h).prodMk ml)).prodMk (measurable_snd.add_const h)

/-- Only the comparison at the landing point needs the global one-sided
error estimate. Cap that error at the full price of one transition. -/
def landingFee (G : TransverseFlow v s) (w E : Point → ℝ≥0∞) (C A D h : ℝ) (z : Point) :=
  nearCost w A D h z.1 z.2 + min (ENNReal.ofReal C) (E (land G h z.swap))

theorem landing_measurable (G : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (mw : Measurable w) (me : Measurable E) (C A D h : ℝ) :
    Measurable (landingFee G w E C A D h) :=
  (near_measurable mw A D h).add
    (measurable_const.min (me.comp ((land_measurable G hv h).comp measurable_swap)))

theorem landing_total (G : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (mw : Measurable w) (me : Measurable E) (na : 0 ≤ A) (nd : 0 ≤ D) (C h : ℝ) :
    (∫⁻ z, landingFee G w E C A D h z) ≤
      (ENNReal.ofReal (2 * (A * |h|)) + ENNReal.ofReal (2 * D)) * (∫⁻ z, w z) +
      ((∫⁻ z, E z) + ENNReal.ofReal C * (ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t)) := by
  let W := fun z : Point => min (ENNReal.ofReal C) (E (land G h z.swap))
  have mW : Measurable W :=
    measurable_const.min (me.comp ((land_measurable G hv h).comp measurable_swap))
  change (∫⁻ z, Function.uncurry (nearCost w A D h) z + W z) ≤ _
  rw [lintegral_add_right _ mW,Measure.volume_eq_prod,
    lintegral_prod _ (near_measurable mw A D h).aemeasurable,
    lintegral_prod _ mW.aemeasurable,lintegral_prod_symm _ me.aemeasurable]
  apply add_le_add (near_total mw na nd h).le
  apply (moved_cost G hv (fun a t => min (ENNReal.ofReal C) (E (t,a)))
    (fun _ _ => min_le_left ..) h).trans
  exact add_le_add (lintegral_mono fun _ => lintegral_mono fun _ => min_le_right ..) le_rfl

theorem landing_low {p b a t u h θ : ℝ} {V : ℝ → ℝ → ℝ}
    (sep : 2 * b < p) (low : θ ≤ b)
    (hor : Controlled g w) (vert : Controlled (g ∘ Prod.swap) (w ∘ Prod.swap))
    (na : 0 ≤ A) (vel : ∀ z, |v z| ≤ A) (near : |u - (a + h)| ≤ D)
    (err : ∀ z : Point, above V g z.2 z.1 ≤ E z) :
    let z := land G h (t,a)
    ENNReal.ofReal ((p - 2 * b) * truncate p b (V z.2 z.1)) ≤
      landingFee G w E (p - 2 * b) A D h (a,t) + ENNReal.ofReal |g (t,u) - θ| := by
  intro z
  have pos := sub_pos.mpr sep
  have cap : (p - 2 * b) * truncate p b (V z.2 z.1) ≤ p - 2 * b :=
    mul_le_of_le_one_right pos.le (min_le_left ..)
  have step : (p - 2 * b) * truncate p b (V z.2 z.1) ≤ max 0 (V z.2 z.1 - b) := by
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) pos.le).trans
    rw [mul_max_of_nonneg _ _ pos.le,mul_zero,mul_div_cancel₀ _ pos.ne']
  change _ ≤ nearCost w A D h a t + min (ENNReal.ofReal (p - 2*b)) (E z) + _
  rw [add_min,min_add]
  refine le_min (le_add_right (le_add_left (ENNReal.ofReal_le_ofReal cap))) ?_
  by_cases small : V z.2 z.1 ≤ b
  · simp [truncate_low sep small]
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge small))] at step
  have key : (p - 2 * b) * truncate p b (V z.2 z.1) ≤
      |g z - g (t,u)| + (V z.2 z.1 - g z) + |g (t,u) - θ| := by
    linarith [le_abs_self (g z - g (t,u)),le_abs_self (g (t,u) - θ)]
  refine (ENNReal.ofReal_le_ofReal key).trans ((ENNReal.ofReal_add_le ..).trans
    (add_le_add ((ENNReal.ofReal_add_le ..).trans (add_le_add ?_ (err z))) le_rfl))
  exact near_cost (G := G) hor vert na vel h a t u near

end SquarePacking.WastedSpace.SharpWaste.Gap
