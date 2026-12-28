module

public import SquarePacking.WastedSpace.SharpWaste.NeighborhoodCost
public import SquarePacking.WastedSpace.SharpWaste.TiltBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Straight columns and moving paths

On a label with Jacobian at least a half, twice the weighted speed
bounds the entire excursion. The first moment in (2.2) now suffices
without an excursion estimate on the discarded labels.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ}

theorem label_travel (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (speed : ∀ p, |v p| ≤ w p)
    {t r y : ℝ} (ht : t ∈ Icc s r) (jac : ∀ u ∈ Icc s r, 1 / 2 ≤ F.jacobian u y) :
    |F.position t y - y| ≤ 2 * labelMass F w s r y := by
  let p := fun u => (F.position u y, u)
  have cp : Continuous p := (F.continuous_trajectory y).prodMk continuous_id'
  have ci : Continuous (fun u => w (p u) * F.jacobian u y) :=
    (cw.comp cp).mul ((F.continuous_jacobian hv).comp (continuous_id'.prodMk continuous_const))
  have cv : Continuous (fun u => v (p u)) := hv.continuous.comp cp
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => F.velocity u y)
    (cv.intervalIntegrable (μ := volume) s t)
  rw [F.initial] at eq
  rw [← eq, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    labelMass, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (setIntegral_mono_set (ci.integrableOn_Icc.const_mul 2)
    (ae_of_all _ fun u => mul_nonneg (by norm_num)
      (mul_nonneg ((abs_nonneg _).trans (speed _)) (F.jacobian_pos _ _).le))
    (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl ht.2)))
  apply setIntegral_mono_on cv.abs.integrableOn_Icc (ci.integrableOn_Icc.const_mul _)
    measurableSet_Icc
  intro u hu
  apply (speed (p u)).trans
  have n := (abs_nonneg _).trans (speed (p u))
  nlinarith [jac u ⟨hu.1, hu.2.trans ht.2⟩]

theorem discard_travel (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (speed : ∀ p, |v p| ≤ w p) (iw : Integrable w)
    {r S : ℝ} (sr : s ≤ r) (ps : 0 < S) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ((∫ p, w p) / (S / 4)) ∧
    ∀ y ∉ U, (∀ u ∈ Icc s r, 1 / 2 ≤ F.jacobian u y) →
    ∀ t ∈ Icc s r, |F.position t y - y| ≤ S / 2 := by
  have nw (p) := (abs_nonneg _).trans (speed p)
  obtain ⟨ii, eq⟩ := section_mass F hv cw nw iw sr
  let U := {y | S / 4 ≤ labelMass F w s r y}
  have m : MeasurableSet U :=
    (isClosed_le continuous_const (continuous_labelMass F hv cw sr)).measurableSet
  refine ⟨U, m, (tail_volume ii (labelMass_nonneg F nw s r) (by positivity)).trans ?_, ?_⟩
  · rw [eq]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (setIntegral_le_integral iw (ae_of_all _ nw)) (by positivity))
  intro y hy jac t ht
  exact (label_travel F hv cw speed ht jac).trans (by
    linarith [show labelMass F w s r y ≤ S / 4 from le_of_not_ge hy])

end SquarePacking.WastedSpace.SharpWaste
