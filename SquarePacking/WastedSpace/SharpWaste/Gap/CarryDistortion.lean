module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TurnBudget
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Density change between physical abscissas on two curved leaves -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

private theorem ratio_bound {u z j k : ℝ} (pj : 0 < j) :
    |((1 + z ^ 2) / k)⁻¹ * ((1 + u ^ 2) / j) - 1| ≤
      (1 + u ^ 2) / j * |k - j| + u ^ 2 + z ^ 2 := by
  let d := (1 + u ^ 2) / j
  have pd : 0 < d := by unfold d; positivity
  have eq : ((1 + z ^ 2) / k)⁻¹ * d - 1 =
      (d * (k - j) + u ^ 2 - z ^ 2) / (1 + z ^ 2) := by
    rw [inv_div]
    unfold d
    field_simp
    ring
  change |((1 + z ^ 2) / k)⁻¹ * d - 1| ≤ d * |k - j| + u ^ 2 + z ^ 2
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 1 + z ^ 2)]
  apply (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (sq_nonneg z)]
  apply add_le_add _ le_rfl
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos pd,abs_of_nonneg (sq_nonneg u)]

def carryDistortion (F : TransverseFlow v s) (G : TransverseFlow w r) (a b x : ℝ) :=
  ENNReal.ofReal |carryRate F G a b x - 1|

theorem carry_distortion (h : TransversePair F G) {M : ℝ} (slow : ∀ z, |w z| ≤ M)
    (a b x : ℝ) :
    let y := crossingLabel G F a x
    carryDistortion F G a b x ≤ ENNReal.ofReal (2 * M ^ 2) +
      ENNReal.ofReal |crossingRate G F a x| * leafFlux F G a b y := by
  intro y
  let j := F.jacobian (leafTime F G a y) y
  let k := F.jacobian (leafTime F G b y) y
  let u := w (G.position x a,x)
  let z := w (leafTime F G b y,leafX F G b y)
  have pj : 0 < j := F.jacobian_pos ..
  have e : crossingRate G F a x = (1 + u ^ 2) / j := by
    unfold j y leafTime
    rw [h.leaf_inverse]
    rfl
  have rate : carryRate F G a b x = ((1 + z ^ 2) / k)⁻¹ * ((1 + u ^ 2) / j) := by
    change (crossingRate G F b (leafX F G b y))⁻¹ * crossingRate G F a x = _
    rw [e,crossingRate,h.leaf_label]
    rfl
  have low : u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr ((slow _).trans (le_abs_self _))
  have high : z ^ 2 ≤ M ^ 2 := sq_le_sq.mpr ((slow _).trans (le_abs_self _))
  have price : ENNReal.ofReal |k - j| ≤ leafFlux F G a b y :=
    step_distortion h.smooth right_mem_uIcc left_mem_uIcc
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right price _))
  rw [carryDistortion,rate,abs_of_pos (crossing_positive ..),e,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ratio_bound pj).trans (by linarith only [low,high]))

/-- The velocity error is integrated only over X. The Jacobian error is
shared across all the physical comparisons in a separated chain. -/
theorem distortion_budget (h : TransversePair F G) {M : ℝ} (slow : ∀ z, |w z| ≤ M)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i)) :
    (∑ i ∈ I, ∫⁻ x in X i, carryDistortion F G (a i) (b i) x) ≤
      ENNReal.ofReal (2 * M ^ 2) * (∑ i ∈ I, volume (X i)) + ∫⁻ t, lineFlux v t := by
  apply le_trans _ (add_le_add le_rfl (h.leaf_flux_sum ord))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply le_trans _ (add_le_add le_rfl
    (setLIntegral_le_lintegral (crossingLabel G F (a i) '' X i) _))
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F (a i)) (mx i hi)
    (fun x _ => (crossing_derivative G F h.smooth h.normal (a i) x).hasDerivWithinAt)
    (h.labels (a i)).1.injOn,← setLIntegral_const,← lintegral_add_left measurable_const]
  exact lintegral_mono fun x => carry_distortion h slow _ _ x

end SquarePacking.WastedSpace.SharpWaste.Gap
