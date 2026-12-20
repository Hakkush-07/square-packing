module

public import SquarePacking.WastedSpace.OrientationThreshold.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A test supported by two displaced phases

The integral of the prediction error is O(E(E+A)). Multiplication by
the squared inclination then costs at most O(b² E(E+A)).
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

def target (q : UnitSquare) : ℂ :=
  act (gridPhase (q.center.2 - 1 / 2)) * act (gridPhase (q.center.1 - 1 / 2))

def error (p : Point) : ℝ :=
  mismatch P .vertical (F .vertical) p * deviation P F .horizontal p.swap +
  (deviation P F .vertical p + mismatch P .vertical (F .vertical) p) *
    mismatch P .horizontal (F .horizontal) p.swap

theorem mismatch_nn (d) (p) : 0 ≤ mismatch P d (F d) p :=
  indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem error_nn (p) : 0 ≤ error P F p :=
  add_nonneg (mul_nonneg (mismatch_nn ..) (norm_nonneg _))
    (mul_nonneg (add_nonneg (norm_nonneg _) (mismatch_nn ..)) (mismatch_nn ..))

theorem weighted_error_integral (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x : ∀ d, Controls (F d) (mismatch P d (F d)) A)
    {χ : Point → ℝ} (cc : Continuous χ) (unit : ∀ p, χ p ∈ Icc 0 1)
    (y : ∀ d, Controls (F d) (weightedDeviation P F χ d) B) :
    (∫⁻ p, ENNReal.ofReal (χ p * error P F p)) ≤ ENNReal.ofReal (A*B+(B+A)*A) := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint ha ha
  have c (d) : ContDiff ℝ ∞ (lift P F d) := (F d).contDiff_predictedLift
    (d.contDiff_velocity _ hd _) (contDiff_gridPhaseRate d _ hd ht.le)
  have mv (d) : Measurable (mismatch P d (F d)) :=
    ((d.measurable_phase tile hd).sub
      (continuous_gridPhase.comp (c d).continuous).measurable).norm.indicator
        (measurableSet_Icc.prod measurableSet_Icc)
  have my (d) : Measurable (weightedDeviation P F χ d) :=
    (cc.comp d.physical.continuous).measurable.mul
      ((continuous_gridPhase.comp (c d).continuous).sub continuous_const).norm.measurable
  have nn (d p) : 0 ≤ weightedDeviation P F χ d p :=
    mul_nonneg (unit _).1 (norm_nonneg _)
  have m : Measurable (fun p : Point => ENNReal.ofReal (mismatch P .vertical (F .vertical) p) *
      ENNReal.ofReal (weightedDeviation P F χ .horizontal p.swap)) :=
    (mv _).ennreal_ofReal.mul ((my _).comp measurable_swap).ennreal_ofReal
  have e (p : Point) : ENNReal.ofReal (χ p * error P F p) ≤
      ENNReal.ofReal (mismatch P .vertical (F .vertical) p) *
        ENNReal.ofReal (weightedDeviation P F χ .horizontal p.swap) +
      ENNReal.ofReal (weightedDeviation P F χ .vertical p + mismatch P .vertical (F .vertical) p) *
        ENNReal.ofReal (mismatch P .horizontal (F .horizontal) p.swap) := by
    rw [← ENNReal.ofReal_mul (mismatch_nn ..),
      ← ENNReal.ofReal_mul (add_nonneg (nn ..) (mismatch_nn ..)),
      ← ENNReal.ofReal_add (mul_nonneg (mismatch_nn ..) (nn ..))
        (mul_nonneg (add_nonneg (nn ..) (mismatch_nn ..)) (mismatch_nn ..))]
    apply ENNReal.ofReal_le_ofReal
    simp only [error,weightedDeviation]
    rw [show TransportDirection.horizontal.physical p.swap = p by rfl,
      show TransportDirection.vertical.physical p = p by rfl]
    linarith only [mul_le_of_le_one_left (mul_nonneg (mismatch_nn P F .vertical p)
      (mismatch_nn P F .horizontal p.swap)) (unit p).2]
  apply (lintegral_mono e).trans
  rw [lintegral_add_left m,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (interaction P F ha ht small hA (x _) (y _))
    (interaction P F ha ht small (add_nonneg hB hA) ((y _).add (x _) hB hA) (x _))

private theorem error_integral (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x : ∀ d, Controls (F d) (mismatch P d (F d)) A)
    (y : ∀ d, Controls (F d) (deviation P F d) B) :
    (∫⁻ p, ENNReal.ofReal (error P F p)) ≤ ENNReal.ofReal (A*B+(B+A)*A) := by
  simpa only [one_mul] using weighted_error_integral P F ha ht small hA hB x
    (χ := fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun d => (y d).weaken (fun p => by simp [weightedDeviation]) le_rfl)

private theorem point {z w Z W : ℂ} (nz : ‖z‖ = 1) (nw : ‖w‖ = 1)
    (nZ : ‖Z‖ = 1) (nW : ‖W‖ = 1) {c d b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hz : ‖Z - z‖ ≤ c + 8 * b) (hw : ‖W - w‖ ≤ d + 8 * b) :
    ‖act Z * act W - act z * act w‖ ≤
      32*b + (c*‖W-1‖ + (‖Z-1‖+c)*d) := by
  rw [show act Z * act W - act z * act w =
    (act Z-act z)*act W + act z*(act W-act w) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have u := (act_lip nZ nz).trans hz
  have v := (act_lip nW nw).trans hw
  have x : ‖act z‖ ≤ ‖Z-1‖ + c + 8*b := by
    have t := norm_sub_le_norm_sub_add_norm_sub z Z 1
    rw [norm_sub_rev z Z] at t
    linarith only [t,hz,(act_le nz).2]
  have u1 := mul_le_mul_of_nonneg_right u (norm_nonneg (act W))
  have v1 := mul_le_mul_of_nonneg_left v (norm_nonneg (act z))
  have e := mul_le_mul_of_nonneg_left (act_le nW).2 hc
  have f := mul_le_mul_of_nonneg_left (act_le nW).1 hb
  have g := mul_le_mul_of_nonneg_left (act_le nz).1 hb
  by_cases t : d ≤ 2
  · linarith only [u1,v1,e,f,g,mul_le_mul_of_nonneg_right x hd,
      mul_le_mul_of_nonneg_left t hb]
  · linarith only [u1,e,f,
      mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
        (add_le_add (act_le nW).1 (act_le nw).1)) (norm_nonneg (act z)),
      mul_le_mul_of_nonneg_left (le_of_not_ge t) (add_nonneg (norm_nonneg (Z-1)) hc),x,hb]

theorem field_error (ha : 0 ≤ a) {i : Fin n} {p : Point} (mem : p ∈ (P.tile i).openTile)
    {b : ℝ} (hb : 0 < b) (small : b ≤ 1 / 16) (cap : (P.tile i).inclination ≤ b) :
    ‖field P F p - target (P.tile i)‖ ≤ 32*b + error P F p := by
  have step (d : TransportDirection) :
      ‖gridPhase (lift P F d (d.physical.symm p)) - d.component (P.centerPhase p)‖ ≤
        mismatch P d (F d) (d.physical.symm p) + 8*b := by
    have inside := P.contained i ((P.tile i).openTile_subset_closedTile mem)
    have mem' : d.physical.symm p ∈ rect a a := by
      cases d <;> first | exact inside | exact ⟨inside.2,inside.1⟩
    have h := d.centerPhase_error_of_completion P (P.realCompletion ha ha) mem
      (cap.trans (by unfold slopeCutoffAngle; linarith [Real.pi_gt_three]))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (d.phase P.pinwheelCompletion
      (d.physical.symm p)) _).trans
    rw [mismatch,indicator_of_mem mem',norm_sub_rev, norm_sub_rev _ (d.component _)]
    exact add_le_add le_rfl (h.trans (mul_le_mul (by linarith [Real.pi_lt_four]) cap
      (P.tile i).inclination_nonneg (by norm_num)))
  simp only [P.centerPhase_of_mem mem] at step
  exact point (norm_gridPhase _) (norm_gridPhase _) (norm_gridPhase _) (norm_gridPhase _)
    (mismatch_nn ..) (mismatch_nn ..) hb.le (step .vertical) (step .horizontal)

/-- A bounded smooth test, with its full derivative and tile-approximation budgets. -/
theorem localized :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ {n : ℕ} {a b : ℝ} (P : Packing (Fin n) a a),
      0 ≤ a → 0 < b → b ≤ δ → (∀ i, (P.tile i).inclination ≤ b) →
      let E := P.waste
      let A := P.angularEnergy
      ∃ (u : Point → ℂ) (e : Point → ℝ), ContDiff ℝ 1 u ∧ (∀ p, ‖u p‖ ≤ 1) ∧
        (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → u p = 0) ∧
        (∀ v, Axis v → (∫⁻ p, ‖directional v u p‖ₑ) ≤
          ENNReal.ofReal (C*(A+b*E*(E+A)))) ∧
        (∀ p, 0 ≤ e p) ∧ (∫⁻ p, ENNReal.ofReal (e p)) ≤ ENNReal.ofReal (C*E*(E+A)) ∧
        ∀ i p, p ∈ (P.tile i).openTile → ‖u p-target (P.tile i)‖ ≤ 32*b+e p := by
  obtain ⟨τ,ht,small,C,hC,pred⟩ := predicted
  obtain ⟨B,hB,δ,hδ,rate⟩ := transverse_rate
  refine ⟨16+16*B*C+3*C^2,by positivity,min δ τ,lt_min hδ ht,?_⟩
  intro n a b P ha hb bd cap
  have h := pred ha P
  dsimp only at h
  choose s F ext x y using h
  have e := P.waste_nonneg ha ha
  have a0 : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have le := (le_min_iff.mp bd).2
  have hd := P.pinwheelCompletion_disjoint ha ha
  have z (d : TransportDirection) : Controls (F d) (variation P F d) (B*b*P.waste) :=
    Controls.transverse (F d) ((d.contDiff_velocity _ hd _).of_le (by simp))
      ((contDiff_gridPhaseRate d _ hd ht.le).of_le (by simp))
      (rate P ha hb (le_min_iff.mp bd).1 le cap d)
  refine ⟨field P F,error P F,field_smooth P F ha ht.le,field_le P F,
    field_incoming P F ha ht.le ext,?_,error_nn P F,?_,fun i p m =>
    field_error P F ha m hb (le.trans small) (cap i)⟩
  · intro v hv
    apply (field_gradient P F ha ht small (by positivity) (by positivity) z y v hv).trans
    apply ENNReal.ofReal_le_ofReal
    have l : 0 ≤ b*P.waste*(P.waste+P.angularEnergy) := by positivity
    linarith only [mul_nonneg (show 0 ≤ 16*B*C+3*C^2 by positivity) a0,
      mul_nonneg (show 0 ≤ 16+3*C^2 by positivity) l]
  · apply (error_integral P F ha ht small (by positivity) (by positivity) x y).trans
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_nonneg (show 0 ≤ 16+16*B*C by positivity)
      (show 0 ≤ P.waste*(P.waste+P.angularEnergy) by positivity),
      show 0 ≤ C^2*P.waste*P.angularEnergy by positivity]

end SquarePacking.WastedSpace.OrientationThreshold
