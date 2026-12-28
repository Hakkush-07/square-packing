module

public import SquarePacking.WastedSpace.SharpWaste.JumpCost
public import SquarePacking.Fourier.DetectorConcentration
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of a phase with a monotone lift and finitely many corrections

Use the same bound for every subdivision, including those that meet a
discontinuity. The cost of a jump is measured on the circle.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem variation_le {f : ℝ → ℂ} {V : ℝ → ℝ} {a b : ℝ}
    (step : ∀ u v, u ≤ v → ‖f v - f u‖ ≤ V v - V u) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (V b - V a) := by
  have mono : Monotone V := fun u v h => sub_nonneg.mp ((norm_nonneg _).trans (step u v h))
  apply iSup_le
  rintro ⟨n, u, hu, mem⟩
  change (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤ _
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => step (u i) (u (i + 1)) (hu (Nat.le_succ i)))).trans
  rw [Finset.sum_range_sub (fun i => V (u i))]
  exact sub_le_sub (mono (mem n).2) (mono (mem 0).1)

private theorem phase_add_dist (a b c d : ℝ) :
    ‖gridPhase (a + c) - gridPhase (b + d)‖ ≤
      ‖gridPhase a - gridPhase b‖ + ‖gridPhase c - gridPhase d‖ := by
  rw [gridPhase_add, gridPhase_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (gridPhase b * gridPhase c) _).trans_eq
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_gridPhase,
    norm_gridPhase, mul_one, one_mul]

variable {ι : Type*}

private theorem phase_sum_dist (s : Finset ι) (f g : ι → ℝ) :
    ‖gridPhase (∑ i ∈ s, f i) - gridPhase (∑ i ∈ s, g i)‖ ≤
      ∑ i ∈ s, ‖gridPhase (f i) - gridPhase (g i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (phase_add_dist ..).trans (add_le_add le_rfl ih)

/-- The continuous part pays its increase times 2π. Each correction pays
only for changes in its phase, so a whole turn costs zero. -/
theorem phase_variation_le (s : Finset ι) {a b : ℝ} (H : ℝ → ℝ) (mono : Monotone H)
    (f J : ι → ℝ → ℝ) (B : ι → ℝ)
    (budget : ∀ i, ∀ t, 0 ≤ J i t ∧ J i t ≤ B i)
    (step : ∀ i, ∀ u v, u ≤ v →
      ‖gridPhase (f i v) - gridPhase (f i u)‖ ≤ J i v - J i u) :
    eVariationOn (fun t => gridPhase (H t + ∑ i ∈ s, f i t)) (Icc a b) ≤
      ENNReal.ofReal (2 * Real.pi * (H b - H a) + ∑ i ∈ s, B i) := by
  let V := fun t => 2 * Real.pi * H t + ∑ i ∈ s, J i t
  apply le_trans (b := ENNReal.ofReal (V b - V a))
  · apply variation_le
    intro u v huv
    have lift := norm_gridPhase_sub_le (H v) (H u)
    rw [abs_of_nonneg (sub_nonneg.mpr (mono huv))] at lift
    have rest := (phase_sum_dist s (fun i => f i v) (fun i => f i u)).trans
      (Finset.sum_le_sum fun i _ => step i u v huv)
    rw [Finset.sum_sub_distrib] at rest
    apply (phase_add_dist ..).trans
    exact (add_le_add lift rest).trans_eq (by unfold V; ring)
  · apply ENNReal.ofReal_le_ofReal
    have endcost := Finset.sum_le_sum (s := s) (fun i _ => (budget i b).2)
    have start := Finset.sum_nonneg (s := s) (fun i _ => (budget i a).1)
    unfold V
    linarith only [endcost, start]

end SquarePacking.WastedSpace.SharpWaste
