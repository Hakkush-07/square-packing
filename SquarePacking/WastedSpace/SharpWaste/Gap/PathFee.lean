module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WidthCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing leaves with a large accumulated planar charge
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
    {s r δ y H B p : ℝ} {cost : ℝ → ℝ} {v : Point → ℝ}
    {F : TransverseFlow v s} {w : Point → ℝ≥0∞}

def toll (F : TransverseFlow v s) (w : Point → ℝ≥0∞) (y r z : ℝ) :=
  ∫⁻ u in Icc s r, w (move F y u z,u)

theorem toll_exclusion (budget : EntryBudget tile δ d F r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r)
    (pp : 0 < p) (pb : 0 < B) (ph : 0 < H) (sh : H ≤ 1 / 2)
    {E A τ : ℝ} (pt : 0 < τ) (a : 0 ≤ A) (mass : (∫ z, cost z) ≤ E) (mw : Measurable w)
    (fee : (∫⁻ z, w z) ≤ ENNReal.ofReal A) :
    ∃ U : Set ℝ, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (E / H + 2 * (2 * p) * E / B + E + 3 * A / τ) ∧
      ∀ z ∉ U, Safe F cost y p H B z ∧ toll F w y r z ≤ ENNReal.ofReal τ := by
  obtain ⟨X,mx,cx,ok⟩ := safe_exclusion budget hv hy pp pb ph mass
  have meas : Measurable (Function.uncurry fun z u => w (move F y u z,u)) :=
    mw.comp (measurable_swap.comp ((flight_measurable (F := F) (y := y) hv measurable_id).comp
      measurable_swap))
  have mt : Measurable (toll F w y r) :=
    meas.lintegral_prod_right' (ν := volume.restrict (Icc s r))
  have total : (∫⁻ z, Xᶜ.indicator (toll F w y r) z) ≤ ENNReal.ofReal (3 * A / τ * τ) := by
    rw [lintegral_indicator mx.compl]
    unfold toll
    rw [lintegral_lintegral_swap meas.aemeasurable,
      div_mul_cancel₀ _ pt.ne']
    have lim : (ENNReal.ofReal (1 + 4 * H)) * ∫⁻ z, w z ≤ ENNReal.ofReal (3 * A) := by
      apply (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith : 1 + 4 * H ≤ 3)) _).trans
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_right fee _
    refine le_trans ?_ lim
    rw [Measure.volume_eq_prod,lintegral_prod_symm _ mw.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_trans _ (setLIntegral_le_lintegral (Icc s r) _)
    exact setLIntegral_mono' measurableSet_Icc fun u hu =>
      safe_marginal budget hv hy mx.compl ok ph.le sh hu (fun z => w (z,u))
  obtain ⟨Y,my,cy,get⟩ := width_markov (mt.indicator mx.compl) pt total
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans mass
  refine ⟨X ∪ Y,mx.union my,(measure_union_le ..).trans ((add_le_add cx cy).trans ?_),?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  intro z good
  have out : z ∉ X := fun m => good (.inl m)
  have h := get z fun m => good (.inr m)
  rw [indicator_of_mem (show z ∈ Xᶜ from out)] at h
  exact ⟨ok z out,h⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
