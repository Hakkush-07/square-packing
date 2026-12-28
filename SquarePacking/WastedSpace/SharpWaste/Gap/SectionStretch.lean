module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CarryDistortion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing abscissas with a separate squared slope on each section -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def slopeSquare (G : TransverseFlow w r) (a x : ℝ) :=
  ENNReal.ofReal (w (G.position x a,x) ^ 2)

theorem slopeSquare_measurable (hw : ContDiff ℝ 1 w) (a : ℝ) :
    Measurable (slopeSquare G a) :=
  ((hw.continuous.comp ((G.continuous_trajectory a).prodMk continuous_id')).pow 2).measurable
    |>.ennreal_ofReal

/-- Keep the terminal square multiplied by the derivative of the
change of coordinates. Its integral is then on the terminal leaf. -/
theorem stretch_point (h : TransversePair F G) (a b x : ℝ) :
    carryDistortion F G a b x ≤
      slopeSquare G a x + ENNReal.ofReal |carryRate F G a b x| *
        slopeSquare G b (carryX F G a b x) +
      ENNReal.ofReal |crossingRate G F a x| * leafFlux F G a b (crossingLabel G F a x) := by
  let y := crossingLabel G F a x
  let j := F.jacobian (leafTime F G a y) y
  let k := F.jacobian (leafTime F G b y) y
  let u := w (G.position x a,x)
  let z := w (leafTime F G b y,leafX F G b y)
  let q := crossingRate G F a x
  let t := carryRate F G a b x
  have pq : 0 < q := crossing_positive ..
  have pt : 0 < t := carry_positive ..
  have first : q * j = 1 + u ^ 2 := by
    unfold q j y leafTime
    rw [h.leaf_inverse,crossingRate,div_mul_cancel₀ _ (F.jacobian_pos ..).ne']
  have last : t * (1 + z ^ 2) = q * k := by
    change (crossingRate G F b (leafX F G b y))⁻¹ * q * (1 + z ^ 2) = _
    rw [crossingRate,h.leaf_label,inv_div]
    change k / (1 + z ^ 2) * q * (1 + z ^ 2) = _
    field_simp
  have price : ENNReal.ofReal |k - j| ≤ leafFlux F G a b y :=
    step_distortion h.smooth right_mem_uIcc left_mem_uIcc
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right price _))
  change ENNReal.ofReal |t - 1| ≤ ENNReal.ofReal (u ^ 2) +
    ENNReal.ofReal |t| * ENNReal.ofReal (z ^ 2) + ENNReal.ofReal |q| * ENNReal.ofReal |k - j|
  rw [abs_of_pos pt,abs_of_pos pq,← ENNReal.ofReal_mul pt.le,← ENNReal.ofReal_mul pq.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr (by
    constructor <;> linarith only [first,last,sq_nonneg u,mul_nonneg pt.le (sq_nonneg z),
      mul_le_mul_of_nonneg_left (le_abs_self (k - j)) pq.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (k - j)) pq.le]))

theorem stretch_section (h : TransversePair F G) (a b : ℝ) {X : Set ℝ}
    (mx : MeasurableSet X) :
    (∫⁻ x in X, carryDistortion F G a b x) ≤
      (∫⁻ x in X, slopeSquare G a x) + (∫⁻ z in carryX F G a b '' X, slopeSquare G b z) +
        ∫⁻ y, leafFlux F G a b y := by
  have mono : StrictMono (carryX F G a b) :=
    (h.ordered_x b).comp (crossing_increasing G F h.smooth h.normal a)
  have cr : Continuous (carryRate F G a b) :=
    ((h.speed_continuous b).comp (h.crossing_continuous a)).mul (h.rate_continuous a)
  have mc := ((h.x_continuous b).comp (h.crossing_continuous a)).measurable
  have sm := slopeSquare_measurable (G := G) h.other
  have mz : Measurable (fun x => slopeSquare G a x + ENNReal.ofReal |carryRate F G a b x| *
      slopeSquare G b (carryX F G a b x)) :=
    (sm a).add (cr.abs.measurable.ennreal_ofReal.mul ((sm b).comp mc))
  apply le_trans _ (add_le_add le_rfl
    (setLIntegral_le_lintegral (crossingLabel G F a '' X) _))
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := carryRate F G a b) mx
      (fun x _ => (h.carry_derivative a b x).hasDerivWithinAt) mono.injective.injOn,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F a) mx
      (fun x _ => (crossing_derivative G F h.smooth h.normal a x).hasDerivWithinAt)
      (h.labels a).1.injOn,← lintegral_add_left (sm a),← lintegral_add_left mz]
  exact lintegral_mono (stretch_point h a b)

end SquarePacking.WastedSpace.SharpWaste.Gap
