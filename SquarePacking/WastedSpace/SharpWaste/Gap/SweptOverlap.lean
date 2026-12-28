module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnTrace
import Mathlib.Tactic.Linarith

/-! # A single waste budget for all return windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Even the buffers at the ends of the windows are paid through the
swept integral, so only the unbuffered regions need bounded overlap. -/
theorem swept_overlap {ι : Type*} {n : ℕ} {L K : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {v : Point → ℝ} {s : ι → ℝ} (I : Finset ι) (F : ∀ i, TransverseFlow v (s i))
    (a b l r : ι → ℝ) (ab : ∀ i ∈ I, a i ≤ b i) (lr : ∀ i ∈ I, l i ≤ r i)
    (count : ∀ p, (∑ i ∈ I, (sweptRegion (F i) (a i) (b i) (l i) (r i)).indicator
      (fun _ => (1 : ℝ)) p) ≤ K) :
    (∑ i ∈ I, Restart.swept (F i) (windowDensity P.pinwheelCompletion)
      (a i) (b i) (l i) (r i)) ≤ K * ((diskArea 200).toReal * P.waste) := by
  let S := fun i => sweptRegion (F i) (a i) (b i) (l i) (r i)
  let w := windowDensity P.pinwheelCompletion
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  obtain ⟨iw,total⟩ := window_density_mass P hl
  have ms (i) : MeasurableSet (S i) := measurable_sweptRegion ..
  let g := fun i => (S i).indicator w
  have ig (i) : Integrable (g i) := iw.indicator (ms i)
  have point (p) : (∑ i ∈ I, g i p) ≤ K * w p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (count p) (nw p))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    change (S i).indicator w p ≤ (S i).indicator (fun _ => (1 : ℝ)) p * w p
    by_cases h : p ∈ S i <;> simp [h]
  have est := integral_mono (integrable_finsetSum I (fun i _ => ig i)) (iw.const_mul K) point
  rw [integral_finsetSum I (fun i _ => ig i),integral_const_mul,total] at est
  apply le_trans _ est
  apply Finset.sum_le_sum
  intro i hi
  unfold g
  rw [integral_indicator (ms i)]
  have eq := swept_integral (F i) (w := w) (continuous_hole_charge _ 200) nw (ab i hi) (lr i hi)
  rw [← ofReal_integral_eq_lintegral_ofReal iw.integrableOn (ae_of_all _ nw)] at eq
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg nw)).mp eq.ge

end SquarePacking.WastedSpace.SharpWaste.Gap
