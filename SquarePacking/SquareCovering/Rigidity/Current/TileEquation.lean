module

public import SquarePacking.SquareCovering.Rigidity.Current.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The smoothed identity before assigning owners -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {m : ℕ} {d : TransportDirection} {A : ℝ}

def alongTile (q : UnitSquare) (w : ℝ) (p : Point) := (w * Real.cos q.angle) • jump q p
def crossTile (q : UnitSquare) (w : ℝ) (p : Point) := (w * -Real.sin q.angle) • jump q p
def forceTile (q : UnitSquare) (w : ℝ) (p : Point) := w • source q p

theorem along_bound (q : UnitSquare) {w : ℝ} (e : w ∈ Icc (0 : ℝ) 1) (p : Point) :
    ‖alongTile q w p‖ ≤ 2 := by
  rw [alongTile, norm_smul, norm_mul, Real.norm_of_nonneg e.1, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right e.1 (Real.abs_cos_le_one _)).trans e.2)).trans (jump_le ..)

theorem cross_bound (q : UnitSquare) {w : ℝ} (e : w ∈ Icc (0 : ℝ) 1) (p : Point) :
    ‖crossTile q w p‖ ≤ 2 := by
  rw [crossTile, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg e.1, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right e.1 (Real.abs_sin_le_one _)).trans e.2)).trans (jump_le ..)

theorem force_bound (q : UnitSquare) {w : ℝ} (e : w ∈ Icc (0 : ℝ) 1) (p : Point) :
    ‖forceTile q w p‖ ≤ 5 := by
  rw [forceTile, norm_smul, Real.norm_of_nonneg e.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) e.2).trans
  unfold source
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_gridPhase]
  have b : ‖1 - (Real.cos q.angle : ℂ)‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
    linarith only [Real.abs_cos_le_one q.angle]
  exact (add_le_add_left (mul_le_mul b (jump_le ..) (norm_nonneg _) (by norm_num)) 1).trans
    (by norm_num)

theorem along_cont (q : UnitSquare) (w : ℝ) : Continuous (alongTile q w) :=
  (continuous_jump q).const_smul (w * Real.cos q.angle)

theorem cross_cont (q : UnitSquare) (w : ℝ) : Continuous (crossTile q w) :=
  (continuous_jump q).const_smul (w * -Real.sin q.angle)

theorem force_cont (q : UnitSquare) (w : ℝ) : Continuous (forceTile q w) := by
  have c : Continuous (source q) := (continuous_const.mul (continuous_jump q)).add
    (continuous_gridPhase.comp continuous_snd)
  exact c.const_smul w

private theorem test_eq (d : TransportDirection) (m : ℕ) (z p : Point) (q : UnitSquare) :
    fderiv ℝ (fun u => (profile d m (z - u) : ℂ)) p (secondAxis q.angle) =
      ↑(Real.sin q.angle * gradient d m (1, 0) (z - p) -
        Real.cos q.angle * gradient d m (0, 1) (z - p)) := by
  have h := (profile_smooth d m).differentiable one_ne_zero
  have g := Complex.ofRealCLM.hasFDerivAt.comp p
    ((h (z - p)).hasFDerivAt.comp p ((hasFDerivAt_const z p).sub (hasFDerivAt_id p)))
  have e : secondAxis q.angle =
      (-Real.sin q.angle) • ((1, 0) : Point) + Real.cos q.angle • ((0, 1) : Point) := by
    ext <;> simp [secondAxis]
  rw [show fderiv ℝ (fun u => (profile d m (z - u) : ℂ)) p = _ from g.fderiv, e,
    map_add, map_smul, map_smul]
  simp [gradient]
  ring

theorem tile_eq (d : TransportDirection) (m : ℕ) (z : Point) (q : UnitSquare) (w : ℝ) :
    (∫ p in q.closedTile, gradient d m (0, 1) (z - p) • alongTile q w p) +
    (∫ p in q.closedTile, gradient d m (1, 0) (z - p) • crossTile q w p) +
    frequency 1 * (∫ p in q.closedTile, profile d m (z - p) • forceTile q w p) = 0 := by
  let ψ (u : Point) := (profile d m (z - u) : ℂ)
  have ct : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.comp
    ((profile_smooth d m).comp (contDiff_const.sub contDiff_id))
  have cp : Continuous (fun u : Point => z - u) := continuous_const.sub continuous_id
  have fi {F : Point → ℂ} (cf : Continuous F) : IntegrableOn F q.closedTile :=
    cf.continuousOn.integrableOn_compact q.isCompact_closedTile
  have i : Continuous (fun p => gradient d m (0, 1) (z - p) • alongTile q w p) :=
    ((grad_continuous ..).comp cp).smul (along_cont ..)
  have j : Continuous (fun p => gradient d m (1, 0) (z - p) • crossTile q w p) :=
    ((grad_continuous ..).comp cp).smul (cross_cont ..)
  have k : Continuous (fun p => frequency 1 * profile d m (z - p) • forceTile q w p) :=
    continuous_const.mul (((profile_smooth ..).continuous.comp cp).smul (force_cont ..))
  have e : (-w : ℂ) * (∫ p in q.closedTile, integrand q ψ p) = 0 := by
    rw [full_tile q ct, mul_zero]
  rw [← integral_const_mul, ← integral_add (fi i) (fi j),
    ← integral_add (f := fun p => gradient d m (0, 1) (z - p) • alongTile q w p +
      gradient d m (1, 0) (z - p) • crossTile q w p) ((fi i).add (fi j)) (fi k)]
  apply Eq.trans _ e
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp only [integrand, ψ, test_eq, alongTile, crossTile, forceTile, Complex.real_smul]
  push_cast
  ring

end Current

end Rigidity

end SquarePacking.SquareCovering
