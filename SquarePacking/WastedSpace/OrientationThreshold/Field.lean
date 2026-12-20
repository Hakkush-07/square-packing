module

public import SquarePacking.WastedSpace.OrientationThreshold.Activation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The localized diagonal test

Multiplying the two activations makes each transverse derivative
come with a phase deviation in the other direction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Fourier TwoOrientationBelow TransverseFlow
open scoped ContDiff

variable {n : ℕ} {a τ : ℝ} (P : Packing (Fin n) a a) {s : TransportDirection → ℝ}
  (F : (d : TransportDirection) →
    TransverseFlow (d.velocity P.pinwheelCompletion (2 * τ)) (s d))

def lift (d : TransportDirection) : Point → ℝ :=
  (F d).predictedLift (gridPhaseRate d P.pinwheelCompletion τ)

def deviation (d : TransportDirection) (p : Point) : ℝ :=
  ‖gridPhase (lift P F d p) - 1‖

def variation (d : TransportDirection) (p : Point) : ℝ :=
  |transverseDerivative (lift P F d) p|

def field (p : Point) : ℂ :=
  activated (lift P F .vertical) p * activated (lift P F .horizontal) p.swap

theorem field_le (p : Point) : ‖field P F p‖ ≤ 1 := by
  rw [field,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (act_le (norm_gridPhase _)).1).trans
    (act_le (norm_gridPhase _)).1

theorem field_smooth (ha : 0 ≤ a) (ht : 0 ≤ τ) : ContDiff ℝ 1 (field P F) := by
  have c (d : TransportDirection) :=
    act_smooth (gridPhysicalLift_smooth _ (P.pinwheelCompletion_disjoint ha ha) ht F d)
  exact ((c .vertical).mul (c .horizontal)).of_le (by simp)

theorem field_incoming (ha : 0 ≤ a) (ht : 0 ≤ τ)
    (ext : ∀ d : TransportDirection, d.ExteriorSection P.pinwheelCompletion (s d)) :
    ∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → field P F p = 0 := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint ha ha
  obtain ⟨c, incoming⟩ := P.exists_incoming_gridPhase_of_rate (P.realCompletion ha ha)
    (P.waste_nonneg ha ha) (2 * τ) s F ext (fun d => gridPhaseRate d tile τ) (fun d p hz => by
      change averagedInclination tile (d.physical p) = 0 at hz
      have r := gridPhaseSpeed_mem tile hd ht (d.physical p)
      rw [hz, mul_zero] at r
      exact neg_eq_zero.mpr (le_antisymm r.2 r.1))
  refine ⟨c,fun p hp => ?_⟩
  have z : gridPhase (lift P F .vertical p) = 1 := incoming .vertical p hp
  simp [field,activated,z,act]

private theorem field_point (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    (p v : Point) (hv : Axis v) :
    ‖directional v (field P F) p‖ ≤ 16*gridPhaseSpeed P.pinwheelCompletion τ p +
      8*(variation P F .vertical p * deviation P F .horizontal p.swap +
        deviation P F .vertical p * variation P F .horizontal p.swap) := by
  let u := gridPhysicalLift P.pinwheelCompletion τ F
  have hd := P.pinwheelCompletion_disjoint ha ha
  have c (d) : ContDiff ℝ ∞ (u d) := gridPhysicalLift_smooth _ hd ht.le F d
  let q := gridPhaseSpeed P.pinwheelCompletion τ p
  have nn : 0 ≤ q := (gridPhaseSpeed_mem _ hd ht.le p).1
  have bound (d d' : TransportDirection) :
      ‖directional v (activated (u d)) p‖ * ‖activated (u d') p‖ ≤
      8*q + 8*(variation P F d (d.physical.symm p) * deviation P F d' (d'.physical.symm p)) := by
    have t := lift_bound P F ha ht small d p v hv
    let r := variation P F d (d.physical.symm p)
    have dr : 0 ≤ r := abs_nonneg _
    have b := (act_deriv (c d) p v).trans (mul_le_mul_of_nonneg_left t (by norm_num))
    have le : ‖directional v (activated (u d)) p‖ ≤ 8*(q+r) := b
    have b1 : ‖activated (u d') p‖ ≤ 1 := (act_le (norm_gridPhase _)).1
    have b2 : ‖activated (u d') p‖ ≤ deviation P F d' (d'.physical.symm p) :=
      (act_le (norm_gridPhase _)).2
    change _ ≤ 8*q + 8*(r*_)
    linarith only [mul_le_mul_of_nonneg_right le (norm_nonneg (activated (u d') p)),
      mul_le_mul_of_nonneg_left b1 nn,mul_le_mul_of_nonneg_left b2 dr]
  change ‖directional v (fun z => activated (u .vertical) z * activated (u .horizontal) z) p‖ ≤ _
  rw [directional_mul v p ((act_smooth (c _)).differentiable (by simp))
    ((act_smooth (c _)).differentiable (by simp))]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have a1 := bound .vertical .horizontal
  have a2 := bound .horizontal .vertical
  change _ ≤ 8*q + 8*(variation P F .vertical p * deviation P F .horizontal p.swap) at a1
  change _ ≤ 8*q + 8*(variation P F .horizontal p.swap * deviation P F .vertical p) at a2
  change _ ≤ 16*q + _
  linarith only [a1,a2]

def weightedDeviation (χ : Point → ℝ) (d : TransportDirection) (p : Point) : ℝ :=
  χ (d.physical p) * deviation P F d p

/-- In each term of the product rule the cutoff can be carried by the
undifferentiated phase. The angular energy outside its support drops out. -/
theorem weighted_field_gradient (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    {A B : ℝ} (ha' : 0 ≤ A) (hb : 0 ≤ B)
    (x : ∀ d, Controls (F d) (variation P F d) A)
    {χ : Point → ℝ} (cc : Continuous χ) (nn : ∀ p, 0 ≤ χ p) {Q : ℝ} (hn : 0 ≤ Q)
    (rate : (∫⁻ p, ENNReal.ofReal (χ p * gridPhaseSpeed P.pinwheelCompletion τ p)) ≤
      ENNReal.ofReal Q)
    (y : ∀ d, Controls (F d) (weightedDeviation P F χ d) B) (v) (hv : Axis v) :
    (∫⁻ p, ENNReal.ofReal (χ p * ‖directional v (field P F) p‖)) ≤
      ENNReal.ofReal (16 * (Q + A*B)) := by
  let q := fun p => χ p * gridPhaseSpeed P.pinwheelCompletion τ p
  have hd := P.pinwheelCompletion_disjoint ha ha
  have c (d) : ContDiff ℝ ∞ (lift P F d) := (F d).contDiff_predictedLift
    (d.contDiff_velocity _ hd _) (contDiff_gridPhaseRate d _ hd ht.le)
  have mv (d) : Measurable (variation P F d) :=
    (continuous_transverseDerivative ((c d).of_le (by simp))).abs.measurable
  have my (d) : Measurable (weightedDeviation P F χ d) :=
    (cc.comp d.physical.continuous).measurable.mul
      ((continuous_gridPhase.comp (c d).continuous).sub continuous_const).norm.measurable
  have dn (d p) : 0 ≤ weightedDeviation P F χ d p := mul_nonneg (nn _) (norm_nonneg _)
  let f (p : Point) := variation P F .vertical p * weightedDeviation P F χ .horizontal p.swap
  let g (p : Point) := weightedDeviation P F χ .vertical p * variation P F .horizontal p.swap
  have mf : Measurable f := (mv _).mul ((my _).comp measurable_swap)
  have fn (p) : 0 ≤ f p := mul_nonneg (abs_nonneg _) (dn _ _)
  have gn (p) : 0 ≤ g p := mul_nonneg (dn _ _) (abs_nonneg _)
  have qn (p) : 0 ≤ q p := mul_nonneg (nn _) (gridPhaseSpeed_mem _ hd ht.le p).1
  have hf : (∫⁻ p, ENNReal.ofReal (f p)) ≤ ENNReal.ofReal (A*B) := by
    have nn (p) : 0 ≤ variation P F .vertical p := abs_nonneg _
    simp only [f,ENNReal.ofReal_mul (nn _)]
    exact interaction P F ha ht small ha' (x .vertical) (y .horizontal)
  have hg : (∫⁻ p, ENNReal.ofReal (g p)) ≤ ENNReal.ofReal (B*A) := by
    have nn (p) : 0 ≤ weightedDeviation P F χ .vertical p := dn _ _
    simp only [g,ENNReal.ofReal_mul (nn _)]
    exact interaction P F ha ht small hb (y .vertical) (x .horizontal)
  have cmp (p) : ENNReal.ofReal (χ p * ‖directional v (field P F) p‖) ≤
      ENNReal.ofReal (16:ℝ)*ENNReal.ofReal (q p) +
      ENNReal.ofReal (8:ℝ)*(ENNReal.ofReal (f p)+ENNReal.ofReal (g p)) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
      ← ENNReal.ofReal_add (fn _) (gn _),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (qn _))
        (mul_nonneg (by norm_num) (add_nonneg (fn _) (gn _)))]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left (field_point P F ha ht small p v hv) (nn p)).trans_eq
    simp only [f,g,q,weightedDeviation]
    rw [show TransportDirection.horizontal.physical p.swap = p by rfl,
      show TransportDirection.vertical.physical p = p by rfl]
    ring
  apply (lintegral_mono cmp).trans
  have mq : Measurable q :=
    cc.measurable.mul (contDiff_gridPhaseSpeed _ hd ht.le).continuous.measurable
  rw [lintegral_add_left (f := fun p => ENNReal.ofReal (16:ℝ) * ENNReal.ofReal (q p))
    (measurable_const.mul mq.ennreal_ofReal),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left mf.ennreal_ofReal]
  apply (add_le_add (mul_le_mul_right rate _)
    (mul_le_mul_right (add_le_add hf hg) _)).trans
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
    ← ENNReal.ofReal_add (mul_nonneg ha' hb) (mul_nonneg hb ha'),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem field_gradient (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    {A B : ℝ} (ha' : 0 ≤ A) (hb : 0 ≤ B)
    (x : ∀ d, Controls (F d) (variation P F d) A)
    (y : ∀ d, Controls (F d) (deviation P F d) B) (v) (hv : Axis v) :
    (∫⁻ p, ‖directional v (field P F) p‖ₑ) ≤
      ENNReal.ofReal (16 * (P.angularEnergy + A*B)) := by
  have rate := rate_mass P ha ht.le
  have hn : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [one_mul,ofReal_norm] using weighted_field_gradient P F ha ht small ha' hb x
    (χ := fun _ => 1) continuous_const (fun _ => zero_le_one) hn
    (by simpa only [one_mul] using rate)
    (fun d => (y d).weaken (fun p => by simp [weightedDeviation]) le_rfl) v hv

end SquarePacking.WastedSpace.OrientationThreshold
