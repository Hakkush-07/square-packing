module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One signed displacement of a material piece

The sign of h can be chosen separately on each group. The argument
uses the variation measure with its atoms at both ends.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}

def gain (Q : Tube tile δ velField reading) (R : Work) (w : ℝ → ℝ) (h : ℝ) :=
  ∫⁻ t, ENNReal.ofReal (2 * w t * max (trace Q R t - trace Q R (t + h)) 0)

theorem signed_shift (law : TimeMeasure (Q.value R) R.first R.last ν)
    [SFinite (Q.withEnds R ν)]
    (c : Continuous (Q.value R)) (nn : ∀ u, 0 ≤ trace Q R u)
    {w : ℝ → ℝ} (cw : Continuous w) (nw : ∀ t, 0 ≤ w t)
    {fee : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ≥0∞}
    (mp : ∀ h, Measurable (P h))
    (nf : ∀ t s x, 0 ≤ fee t s x)
    (cost : ∀ t s, ∀ x ∈ uIcc t s, ∀ u ∈ uIcc t s ∩ Icc R.first R.last,
      (w x - w u) * trace Q R x ≤ fee t s x)
    (pay : ∀ t s, ENNReal.ofReal (fee t s t) ≤ P (s - t) t ∧
      ENNReal.ofReal (fee t s s) ≤ P (t - s) s) (h : ℝ) :
    gain Q R w h ≤
      ENNReal.ofReal |h| * (∫⁻ t, ENNReal.ofReal (w t) ∂Q.withEnds R ν) +
        ((∫⁻ t, P h t) + ∫⁻ t, P (-h) t) := by
  let z := fun t => ENNReal.ofReal (w t * trace Q R t)
  have mz : Measurable z :=
    (cw.measurable.mul (c.measurable.indicator measurableSet_Icc)).ennreal_ofReal
  have fin : (∫⁻ t, z t) ≠ ∞ := by
    have it : Integrable (fun t => w t * trace Q R t) := by
      have eq : (fun t => w t * trace Q R t) = (Icc R.first R.last).indicator (w * Q.value R) := by
        ext t
        by_cases m : t ∈ Icc R.first R.last <;>
          simp [trace,indicator_of_mem,indicator_of_notMem,m]
      rw [eq]
      exact (cw.mul c).integrableOn_Icc.integrable_indicator measurableSet_Icc
    unfold z
    rw [← ofReal_integral_eq_lintegral_ofReal it
      (ae_of_all _ fun t => mul_nonneg (nw t) (nn t))]
    exact ENNReal.ofReal_ne_top
  rw [← sweep_integral cw.measurable.ennreal_ofReal]
  apply cancel_shift h mz fin (sweep_measurable cw.measurable.ennreal_ofReal h) (mp h)
  intro t
  have p := pay t (t + h)
  rw [add_sub_cancel_left,sub_add_cancel_left] at p
  exact (signed_step law t (t + h) cw nw nn (nf t (t + h)) (cost t (t + h))).trans
    (add_le_add le_rfl (add_le_add p.1 p.2))

end SquarePacking.WastedSpace.SharpWaste.Spans
