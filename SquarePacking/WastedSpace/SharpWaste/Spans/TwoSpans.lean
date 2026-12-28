module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Accounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From two first moments to the directional test

The two integrations may use different height sets. Each can
lose part of its second moment and pay an error on the span.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {α : Type*} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (W μ : ℝ) (ν : α → Measure ℝ)
    (d : TransportDirection)

def normalized (E : ℝ) (z : ℝ≥0∞) := (z / ENNReal.ofReal E).toReal

theorem normal_sum {x y z : ℝ≥0∞} {E : ℝ}
    (le : x + y ≤ z) (fin : z / ENNReal.ofReal E ≠ ∞) :
    normalized E x + normalized E y ≤ normalized E z := by
  have k := ENNReal.div_le_div_right le (ENNReal.ofReal E)
  rw [← ENNReal.div_add_div_same] at k
  obtain ⟨a,b⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top fin k)
  unfold normalized
  rw [← ENNReal.toReal_add a b]
  exact ENNReal.toReal_mono fin k

variable {r a s E : ℝ} {z : ℝ≥0∞}

/-- The two losses are measured in normalized energy and first-moment units. -/
def SpanTest (r s a E : ℝ) (z : ℝ≥0∞) :=
  2 * (1 - r) ≤ a * price a * normalized E z + tolerance s / 2

theorem first_moment {M P N err loss : ℝ}
    (pa : 0 < a) (energy : 2 * (1 - r) ≤ a * M + loss)
    (span : M ≤ a / (2 * distance a) * P + distance a / 16 * N + err)
    (cost : P + N ≤ normalized E z) (small : loss + a * err ≤ tolerance s / 2) :
    SpanTest r s a E z := by
  rw [(balance pa).1,show distance a / 16 = price a from rfl] at span
  have h : M ≤ price a * normalized E z + err := by
    rw [← mul_add] at span
    exact span.trans (add_le_add (mul_le_mul_of_nonneg_left cost (price_pos pa).le) le_rfl)
  unfold SpanTest
  linarith only [energy,small,mul_le_mul_of_nonneg_left h pa.le]

/-- Choose a column or row and prove the two span inequalities there. -/
def BothSpans (r s E : ℝ) :=
  let a := normalized E (baseCost Q R long W μ d) / 2 + s
  ∃ l x b : ℝ, l ≤ x ∧ x ≤ b ∧
    SpanTest r s a E (spanCost Q R long W μ ν d l x) ∧
    SpanTest r s a E (spanCost Q R long W μ ν d x b)

theorem two_spans (hs : 0 < s)
    (finiteP : peakCost Q R long W μ d / ENNReal.ofReal E ≠ ∞)
    (finiteN : returnCost Q R long ν d / ENNReal.ofReal E ≠ ∞)
    (b : BothSpans Q R long W μ ν d r s E) :
    Test r s (normalized E (baseCost Q R long W μ d))
      (normalized E (peakCost Q R long W μ d)) (normalized E (returnCost Q R long ν d)) := by
  let a := normalized E (baseCost Q R long W μ d) / 2 + s
  have pa : 0 < a :=
    add_pos_of_nonneg_of_pos (div_nonneg ENNReal.toReal_nonneg (by norm_num)) hs
  obtain ⟨l,x,y,lx,xy,left,right⟩ := b
  have f : (peakCost Q R long W μ d + returnCost Q R long ν d) / ENNReal.ofReal E ≠ ∞ := by
    rw [← ENNReal.div_add_div_same]
    exact ENNReal.add_ne_top.mpr ⟨finiteP,finiteN⟩
  have k := normal_sum (span_split Q R long W μ ν d lx xy) f
  have eq : normalized E (peakCost Q R long W μ d + returnCost Q R long ν d) =
      normalized E (peakCost Q R long W μ d) + normalized E (returnCost Q R long ν d) := by
    unfold normalized
    rw [← ENNReal.div_add_div_same,ENNReal.toReal_add finiteP finiteN]
  rw [eq] at k
  unfold SpanTest at left right
  unfold Test
  have h := mul_le_mul_of_nonneg_left k (mul_pos pa (price_pos pa)).le
  unfold a at h
  linarith only [left,right,h]

end SquarePacking.WastedSpace.SharpWaste.Spans
