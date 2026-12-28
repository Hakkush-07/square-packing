module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingHeight
import Mathlib.Tactic.Linarith

/-! # The missing intervals in entering labels, with a single distortion integral -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real
open scoped Interval

variable {v : Point → ℝ} {s r t : ℝ} {ι : Type} {tile : ι → UnitSquare}
    {δ : ℝ} {d : TransportDirection} {G : TransverseFlow v s}
    {D : ℝ → ℝ}

private theorem interval_change (budget : EntryBudget tile δ d G r D)
    (hv : ContDiff ℝ 1 v) (ht : t ∈ Icc s r) (a b : ℝ) :
    volume (uIoc a b) ≤ volume (uIoc (G.position t a) (G.position t b)) +
      ∫⁻ y in uIoc a b, ENNReal.ofReal (D y) := by
  have eq : (∫⁻ y in uIoc a b, ENNReal.ofReal (G.jacobian t y)) ≤
      volume (uIoc (G.position t a) (G.position t b)) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := G.position t)
      (f' := G.jacobian t) (measurableSet_uIoc (a := a) (b := b))
      (fun z _ => (G.hasDerivAt_position hv t z).hasDerivWithinAt)
      (G.bijective t).injective.injOn (fun _ => 1)
    simp only [abs_of_pos (G.jacobian_pos ..),mul_one,setLIntegral_const,one_mul] at h
    apply h.ge.trans
    apply measure_mono
    rintro _ ⟨z,hz,rfl⟩
    have m := (G.strictMono_position t).monotone
    change _ ∈ Ioc _ _
    rw [← m.map_min,← m.map_max]
    exact ⟨G.strictMono_position t hz.1,m hz.2⟩
  apply le_trans _ (add_le_add eq le_rfl)
  rw [← lintegral_add_right _ budget.measurable.ennreal_ofReal,
    ← one_mul (volume (uIoc a b)),← setLIntegral_const]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_add (G.jacobian_pos ..).le (budget.nonneg _),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (budget.jac z t ht)).1])

theorem separated_widths {I : Finset ℕ} {a b : ℕ → ℝ}
    (budget : EntryBudget tile δ d G r D) (hv : ContDiff ℝ 1 v) (ht : t ∈ Icc s r)
    (sep : SeparatedSteps I a b) :
    (∑ i ∈ I, ENNReal.ofReal (max (a i) (b i) - min (a i) (b i))) ≤
      (∑ i ∈ I, ENNReal.ofReal |G.position t (b i) - G.position t (a i)|) +
        ENNReal.ofReal (∫ y, D y) := by
  rw [ofReal_integral_eq_lintegral_ofReal budget.integrable (ae_of_all _ budget.nonneg)]
  apply le_trans _ (add_le_add le_rfl (sep.incoming volume (fun y => ENNReal.ofReal (D y))))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [uIoc,volume_Ioc,max_sub_min_eq_abs,abs_sub_comm] using
    interval_change budget hv ht (a i) (b i)

end SquarePacking.WastedSpace.SharpWaste.Gap
