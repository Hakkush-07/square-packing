module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Span
public import SquarePacking.WastedSpace.SharpWaste.Spans.SpanGain
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combine two spans without merging their peak and return charges
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging

theorem add_spans {r ε d B E : ℝ} (pe : 0 < ε) (pd : 0 < d) (nb : 0 ≤ B)
    {p₁ p₂ n₁ n₂ T N : ℝ≥0∞}
    (left : OneSpan r ε d (B / 2 + ε) E p₁ n₁)
    (right : OneSpan r ε d (B / 2 + ε) E p₂ n₂)
    (peak : p₁ + p₂ ≤ T) (jump : n₁ + n₂ ≤ N)
    (ft : T / ENNReal.ofReal E ≠ ∞) (fn : N / ENNReal.ofReal E ≠ ∞) :
    Direction r ε d B (normalized E T) (normalized E N) := by
  let A := B / 2 + ε
  have ha : 0 < A := by unfold A; positivity
  constructor
  · have price := mul_le_mul_of_nonneg_left (normal_sum peak ft)
      (show 0 ≤ A * (A / d) by positivity)
    have h : 4 * (1-r) ≤ A * (A / d) * (normalized E T / 2) + tolerance ε := by
      have f := left true
      have g := right true
      simp only [leading, ↓reduceIte] at f g
      unfold A at *
      linarith only [price,f,g]
    have j := mul_le_mul_of_nonneg_right h pd.le
    rw [add_mul, mul_right_comm _ (_ / 2),mul_assoc A,div_mul_cancel₀ _ pd.ne'] at j
    change _ ≤ A ^ 2 * normalized E T + _
    linarith only [j]
  have price := mul_le_mul_of_nonneg_left (normal_sum jump fn) (mul_pos ha pd).le
  have f := left false
  have g := right false
  simp only [leading, Bool.false_eq_true, ↓reduceIte] at f g
  unfold A at price
  linarith only [price,f,g]

variable {α : Type} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : α → Tube tile δ} {R : α → Work} {long : α → Bool} {W μ : ℝ} {ν : α → Measure ℝ}
    {j : TransportDirection} {y L r ε E d : ℝ}

theorem direction_of_spans (pe : 0 < ε) (pd : 0 < d) (hy : y ∈ Icc 0 L)
    {A b : ℝ} (na : 0 ≤ A) (bill : six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal b)
    (tests : ∀ right,
      OneSpan r ε d (A / 2 + ε) E
        (peakOn Q R long W μ j (min y (remote L right)) (max y (remote L right)))
        (returnOn Q R long ν j (min y (remote L right)) (max y (remote L right)))) :
    Direction r ε d A
      (normalized E (peakCost Q R long W μ j)) (normalized E (returnCost Q R long ν j)) := by
  obtain ⟨u,v⟩ := remote_order hy
  have a := tests false
  have c := tests true
  rw [min_eq_right u,max_eq_left u] at a
  rw [min_eq_left v,max_eq_right v] at c
  refine add_spans pe pd na a c (peak_split Q R long W μ j u v)
    (return_split Q R long ν j _ _ _) ?_ ?_
  all_goals
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bill
    rw [six_eq] at fin
    simp only [← ENNReal.div_add_div_same,ENNReal.add_ne_top] at fin
    cases j <;> tauto

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
