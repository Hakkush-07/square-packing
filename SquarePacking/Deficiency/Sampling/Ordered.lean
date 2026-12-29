module

public import SquarePacking.Deficiency.Sampling.Columns
public import SquarePacking.Deficiency.Sampling.Phase
import Mathlib.Tactic.Linarith

/-! # The ordered split works for both signs and every cap mesh

The split is chosen from the column arcs before the physical transfer
error, the exceptional set or any of the cap tests are specified.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.Sampling

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {θ : X → ℝ} {ε ρ p σ : ℝ}

private theorem reflect_test {h : ℝ → ℝ} (test : Ordered.Test h 1 (2 / ε)) :
    Ordered.Test (fun x => h (-x)) 1 (2 / ε) := by
  refine ⟨fun x => ?_, fun x => test.nonneg _, fun x => test.bounded _, fun x y => ?_⟩
  · rw [show -(x + 1) = -x - 1 by ring, test.periodic.sub_eq]
  · simpa only [neg_sub_neg, abs_sub_comm y x] using test.slope (-x) (-y)

/-- Opposite walls can use opposite phase signs on the same split. -/
theorem Coverage.orient (cover : Coverage μ θ ε ρ p) (hs : |σ| = 1) :
    Coverage μ (fun x => σ * θ x) ε ρ p := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · simpa only [one_mul] using cover
  intro h test
  have b := cover _ (reflect_test test)
  have e := test.periodic.intervalIntegral_add_eq (-1) 0
  rw [neg_add_cancel, zero_add] at e
  rw [intervalIntegral.integral_comp_neg, neg_zero, e] at b
  simpa only [neg_one_mul] using b

/-- This estimate is the geometric input replacing a weighted sum at the
column starts by the same test on the physical section. -/
def Transfer (c : ℕ → Ordered.Arc) (s : Finset ℕ) (μ : Measure X)
    (θ : X → ℝ) (ε δ p : ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Ordered.Test h 1 (2 / ε) →
    Ordered.sample c s h ≤ δ + p * ∫ x, h (θ x) ∂μ

/-- Finite (O4) to (O22), conditional on the two physical transfers and
the primitive estimate. The same spatial cut works for every mesh. -/
theorem ordered_mesh [LinearOrder X] [IsFiniteMeasure μ]
    {c : ℕ → Ordered.Arc} {k : ℕ} {t M P R η : ℝ}
    (h₀ : (c 0).tilt = 0) (h₁ : (c (k + 1)).tilt = 0)
    (ht : 0 ≤ t) (hM : ∀ i < k, |(c (i + 1)).tilt| ≤ M)
    (hP : 0 < P) (peak : ∃ i < k, P ≤ |(c (i + 1)).coeff t|)
    (cost : Ordered.totalPrice c t k ≤ Ordered.energy c k + R) (hη : 0 ≤ η)
    (budget : R + M * Ordered.travelError c k + t * Real.sqrt (k * Ordered.energy c k) ≤ η * P) :
    ∃ j ≤ k, ∀ {s B : Set X} {a q θ : X → ℝ} {A ε δ ρ p σ : ℝ},
      IsLowerSet s → MeasurableSet s → MeasurableSet B →
      Measurable a → Integrable a μ → (∀ x, 0 ≤ a x) → Measurable θ →
      0 < A → 0 < ε → 0 ≤ ρ → 0 ≤ p → |σ| = 1 →
      2 * η + M + 2 * Ordered.travelError c k + (2 / ε) * Ordered.energy c k / 2 + δ ≤ ρ →
      Transfer c (Finset.Ico 0 j) (μ.restrict s) θ ε δ p →
      Transfer c (Finset.Ico j k) (μ.restrict sᶜ) θ ε δ p →
      Fit (fun x => σ * θ x) q B ε →
      ∀ m : ℕ, ∃ l r : ℕ → Option X, Admissible s B a A m l ∧ Admissible sᶜ B a A m r ∧
        (columns m l ++ columns m r).Pairwise (· < ·) ∧
        A * (2 * (m / (m + 1 : ℝ)) - mean m (fun i => value q (l i)) -
          mean m (fun i => value q (r i))) ≤
          p * (∫ x, a x ∂μ) + A * (2 * (5 * ε + ρ) + p * μ.real B) := by
  obtain ⟨j, hj, split⟩ := Ordered.ordered_cover h₀ h₁ ht hM hP peak cost hη budget
  refine ⟨j, hj, ?_⟩
  intro s B a q θ A ε δ ρ p σ lower ms mb ma ia na mθ pa pe nr np sign err tl tr fit m
  have left : Coverage (μ.restrict s) θ ε ρ p := by
    intro h test
    have b := (le_min_iff.mp (split h _ _ test)).1.trans (tl h test)
    linarith only [b, err]
  have right : Coverage (μ.restrict sᶜ) θ ε ρ p := by
    intro h test
    have b := (le_min_iff.mp (split h _ _ test)).2.trans (tr h test)
    linarith only [b, err]
  have orient : Measurable (fun x => σ * θ x) := mθ.const_mul _
  obtain ⟨l, r, hl, hr, pay⟩ := paired_mesh ma ia na ms mb pe nr np pa
    ((left.orient sign).arcTests orient pe np) ((right.orient sign).arcTests orient pe np) fit m
  exact ⟨l, r, hl, hr, joint_order lower hl hr, pay⟩

end SquarePacking.Deficiency.Sampling
