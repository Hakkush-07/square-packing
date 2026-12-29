module

public import SquarePacking.Deficiency.WallAllocation.Height
public import SquarePacking.Deficiency.LocalEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One mesh in two orders on the selected physical section

The primitive and its exceptional set are chosen before the cap
levels. The same labels in cap order are then sorted in space. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Sampling LocalEstimates Spans

def wallPrimitive (g : Point → ℝ) (k z : ℝ) (far : Bool) (x : ℝ) :=
  if far then primitive g x z (k + 5) else primitive g x (-5) z

private theorem fit_sign {a u v ε : ℝ} (far : Bool)
    (left : integerDistance (a + u) ≤ ε) (right : integerDistance (a - v) ≤ ε) :
    ∃ m : ℤ, |Int.fract ((if far then 1 else -1 : ℝ) * a) -
      (if far then v else u) - m| ≤ ε := by
  cases far
  · refine ⟨-round (a + u) - ⌊-a⌋, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Int.fract, Int.cast_sub, Int.cast_neg]
    rw [show -a - ↑⌊-a⌋ - u - (-↑(round (a + u)) - ↑⌊-a⌋) =
      -(a + u - ↑(round (a + u))) by ring, abs_neg]
    exact left
  · refine ⟨round (a - v) - ⌊a⌋, ?_⟩
    simp only [↓reduceIte, one_mul, Int.fract, Int.cast_sub]
    rw [show a - ↑⌊a⌋ - v - (↑(round (a - v)) - ↑⌊a⌋) =
      a - v - ↑(round (a - v)) by ring]
    exact right

/-- q only has to cover the nonnegative primitive up to ε away
from the chosen exceptional set B. B may include the exterior of
the board, since its cost is measured on the physical interval. -/
theorem finite_mesh :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {δ E ε : ℝ} (P : Packing (Fin n) k k),
      P.waste ≤ E → 1 ≤ E → 1 / Real.sqrt E ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < ε →
      ∀ (dir : TransportDirection) {z ρ p : ℝ}, z ∈ Icc (0 : ℝ) k → 0 ≤ ρ → 0 ≤ p →
      let μ := volume.restrict (Ioc (0 : ℝ) k)
      let g := magnitude P.pinwheelCompletion δ (across dir)
      ∀ {j : ℕ}, Coverage (μ.restrict (Iic (j : ℝ))) (phase P dir z) ε ρ p →
        Coverage (μ.restrict (Iic (j : ℝ))ᶜ) (phase P dir z) ε ρ p →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * E * Real.sqrt E / ε) ∧
        ∀ (far : Bool) {a q : ℝ → ℝ} {A : ℝ} {B : Set ℝ}, 0 < A →
          Measurable a → Integrable a μ → (∀ x, 0 ≤ a x) → MeasurableSet B →
          (∀ x ∉ B, x ∈ Icc (0 : ℝ) k ∧ wallPrimitive g k z far x ≤ q x + ε) →
          ∀ m : ℕ, ∃ l r : ℕ → Option ℝ,
            Admissible (Iic (j : ℝ)) (B ∪ U) a A m l ∧
            Admissible (Iic (j : ℝ))ᶜ (B ∪ U) a A m r ∧
            (columns m l ++ columns m r).Pairwise (· < ·) ∧
            A * (2 * (m / (m + 1 : ℝ)) - mean m (fun i => value q (l i)) -
              mean m (fun i => value q (r i))) ≤
              p * (∫ x, a x ∂μ) + A * (2 * (5 * ε + ρ) + p * μ.real (B ∪ U)) := by
  obtain ⟨C, pc, both⟩ := two_wall_phases
  refine ⟨C, pc, ?_⟩
  intro n k δ E ε P waste one small cut pe dir z ρ p hz nr np μ g j left right
  obtain ⟨U, mu, size, predict⟩ := both P waste one small cut pe (across dir) z hz
  refine ⟨U, mu, size, ?_⟩
  intro far a q A B pa ma ia na mb upper m
  let σ : ℝ := if far then 1 else -1
  have sign : |σ| = 1 := by cases far <;> simp [σ]
  have meas : Measurable (fun x => σ * phase P dir z x) :=
    (measurable_phase P dir z).const_mul _
  have fit : Fit (fun x => σ * phase P dir z x) q (B ∪ U) ε := by
    intro x out
    obtain ⟨inside, le⟩ := upper x (fun h => out (.inl h))
    obtain ⟨near, away⟩ := predict x inside (fun h => out (.inr h)) _ (phase_eq P dir z x)
    refine ⟨wallPrimitive g k z far x, ?_, le, fit_sign far near away⟩
    unfold wallPrimitive primitive
    split
    · exact intervalIntegral.integral_nonneg (by linarith [hz.2]) fun _ _ => by positivity
    · exact intervalIntegral.integral_nonneg (by linarith [hz.1]) fun _ _ => by positivity
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  obtain ⟨l, r, hl, hr, paid⟩ := paired_mesh ma ia na measurableSet_Iic (mb.union mu)
    pe nr np pa ((left.orient sign).arcTests meas pe np)
    ((right.orient sign).arcTests meas pe np) fit m
  exact ⟨l, r, hl, hr, joint_order (IsLowerSet.Iic _) hl hr, paid⟩

end SquarePacking.Deficiency.WallAllocation
