module

public import SquarePacking.Deficiency.StripFlow.Speed
public import SquarePacking.Deficiency.StripFlow.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A short trajectory from entry to exit

Integrate the comparison with the signed field on just the reference
path. The Jacobian lower bound pays for gaps from its existing cost. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

namespace Transport

variable {n k : ℕ} {P : Packing (Fin n) k k} {T : Transport P} {y e H C : ℝ}

private theorem first_moment {f : ℝ → ℝ} (cf : Continuous f) (ph : 0 < H)
    (small : 128 * (k + 10 : ℝ) * e ≤ H ^ 2) (energy : (∫ t in times k, f t ^ 2) ≤ 2 * e) :
    (∫ t in times k, f t) ≤ H / 8 := by
  let L := (k : ℝ) + 10
  have pl : 0 < L := by unfold L; positivity
  have il : volume.real (times k) = L := by
    rw [times, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (duration k))]
    unfold L
    ring
  have cmp (t) : (16 * L * H) * f t ≤ (64 * L ^ 2) * f t ^ 2 + H ^ 2 := by
    linarith only [sq_nonneg (8 * L * f t - H)]
  have ci : IntegrableOn (fun t => (64 * L ^ 2) * f t ^ 2) (times k) :=
    (cf.pow 2).integrableOn_Icc.const_mul _
  have ic : IntegrableOn (fun _ => H ^ 2) (times k) := integrableOn_const measure_Icc_lt_top.ne
  have fi : IntegrableOn f (times k) := cf.integrableOn_Icc
  have h := integral_mono (fi.const_mul (16 * L * H)) (ci.add ic) cmp
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ci ic, integral_const_mul, setIntegral_const,
    smul_eq_mul, il] at h
  have b : 128 * L * e ≤ H ^ 2 := small
  apply le_of_mul_le_mul_left _ (show 0 < 16 * L * H by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left energy (sq_nonneg L),
    mul_le_mul_of_nonneg_left b pl.le]

def Control (C : ℝ) : Prop :=
  ∀ {n k : ℕ} (P : Packing (Fin n) k k) (p : Point),
    |capVelocity P.pinwheelCompletion cap p| ≤ 4 * |signedField P.pinwheelCompletion cap p| +
      C * windowDensity P.pinwheelCompletion p

theorem control : ∃ C > (0 : ℝ), Control C := by
  obtain ⟨C, pc, b⟩ := signed_speed
  exact ⟨C, pc, fun P => b _ (P.pinwheelCompletion_disjoint (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) cap_pos cap_range⟩

theorem Good.travel (g : T.Good y H e) (pc : 0 < C) (ctrl : Control C)
    (short : 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1) (small : 128 * (k + 10 : ℝ) * e ≤ H ^ 2)
    (reserve : 4 * C * e ≤ H) {t : ℝ} (ht : t ∈ times k) :
    |T.path y t - y| ≤ H := by
  let w := windowDensity P.pinwheelCompletion ∘ TransportDirection.horizontal.physical
  let p : ℝ → Point := fun u => (T.path y u, u)
  let m : ℝ → ℝ := fun u => w (p u) * T.F.jacobian u y
  have cp : Continuous p := (T.F.continuous_trajectory y).prodMk continuous_id'
  have cw : Continuous w :=
    (continuous_hole_charge _ 200).comp TransportDirection.horizontal.physical.continuous
  have cm : Continuous m := (cw.comp cp).mul
    ((T.F.continuous_jacobian T.regular).comp (continuous_id'.prodMk continuous_const))
  have cv : Continuous (fun u => velocity P (p u)) := T.regular.continuous.comp cp
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => T.F.velocity u y)
    (cv.intervalIntegrable (μ := volume) (-5) t)
  rw [T.F.initial, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc] at eq
  have cost : (∫ u in times k, m u) ≤ e := (T.budget.density y).trans g.center
  have first := first_moment (T.continuous_angle y).abs (by linarith [g.size] : 0 < H)
    small (g.energy short)
  have cmp (u) (hu : u ∈ times k) :
      |velocity P (p u)| ≤ 4 * |T.angle y u| + (2 * C) * m u := by
    have jac : 1 / 2 ≤ T.F.jacobian u y := by
      linarith [(abs_le.mp (T.budget.jac y u hu)).1, g.center, g.tiny]
    apply (ctrl P (u, T.path y u)).trans
    apply add_le_add le_rfl
    change C * w (p u) ≤ 2 * C * (w (p u) * T.F.jacobian u y)
    linarith only [mul_le_mul_of_nonneg_left jac
      (mul_nonneg pc.le (show 0 ≤ w (p u) from ENNReal.toReal_nonneg))]
  change |T.F.position t y - y| ≤ H
  rw [← eq]
  apply abs_integral_le_integral_abs.trans
  apply (setIntegral_mono_set cv.abs.integrableOn_Icc (ae_of_all _ fun u => abs_nonneg _)
    (Filter.Eventually.of_forall (show Icc (-5) t ⊆ times k from Icc_subset_Icc le_rfl ht.2))).trans
  have ia : IntegrableOn (fun x => |T.angle y x|) (times k) :=
    (T.continuous_angle y).abs.integrableOn_Icc
  have im : IntegrableOn m (times k) := cm.integrableOn_Icc
  have iv : IntegrableOn (fun x => |velocity P (p x)|) (times k) := cv.abs.integrableOn_Icc
  apply (setIntegral_mono_on iv
    ((ia.const_mul 4).add (im.const_mul (2 * C))) measurableSet_Icc cmp).trans
  simp only [Pi.add_apply]
  rw [integral_add (ia.const_mul 4) (im.const_mul (2 * C)), integral_const_mul, integral_const_mul]
  linarith only [first, reserve, mul_le_mul_of_nonneg_left cost pc.le]

end Transport

end SquarePacking.Deficiency.StripFlow
