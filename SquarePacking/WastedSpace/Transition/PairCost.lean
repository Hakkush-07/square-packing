module

public import SquarePacking.WastedSpace.Transition.WrappedPairs
public import SquarePacking.WastedSpace.Transition.Criterion
public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting the two signed span tests to the sharp directional cost -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Real
open Charging Joint

private theorem rescale {p B ε T r : ℝ} (pp : 0 < p) (up : p ≤ 1)
    (nb : 0 ≤ B) (pe : 0 < ε) (nt : 0 ≤ T)
    (room : 0 < 1 - r - tolerance ε / 4)
    (test : let a := B / p / 2 + ε
            4 * (1 - r) ≤ a * price a * T + tolerance ε) :
    Transition.Spans p (B + 2 * ε) (T / (1 - r - tolerance ε / 4)) := by
  let a := B / p / 2 + ε
  have pa : 0 < a := by unfold a; positivity
  have eq : a * price a * (16 * √2) = 4 * (√a) ^ 3 := by
    unfold price distance
    calc
      _ = 4 * ((√2) ^ 2 / 2) * a * √a := by ring
      _ = _ := by rw [sq_sqrt (by norm_num), pow_succ, sq_sqrt pa.le]; ring
  have base : 16 * √2 / (√a) ^ 3 ≤ T / (1 - r - tolerance ε / 4) := by
    rw [div_le_div_iff₀ (by positivity) room]
    apply le_of_mul_le_mul_left _ (mul_pos pa (price_pos pa))
    have c := mul_le_mul_of_nonneg_right test (pow_nonneg (sqrt_nonneg a) 3)
    change 4 * (1 - r) * (√a) ^ 3 ≤ (a * price a * T + tolerance ε) * (√a) ^ 3 at c
    rw [← mul_assoc,eq]
    linarith only [c]
  refine ⟨⟨pp.le,up⟩,by positivity,div_nonneg nt room.le,?_⟩
  intro s _ high
  have cmp : a ≤ s := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * p by positivity)
    rw [show 2 * p * a = B + 2 * p * ε by unfold a; field_simp]
    linarith only [high,mul_le_mul_of_nonneg_right up pe.le]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (sqrt_nonneg a) (sqrt_le_sqrt cmp) 3)).trans base

/-- A pair of span tests has exactly the factor required by the mixed
inequality. The denominator records the fractional shift and test error. -/
theorem pair_cost {α ι : Type} [Fintype α] {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long full : α → Bool) (W μ : ℝ) (ν : α → Measure ℝ)
    (d : TransportDirection) {p ε E r L y : ℝ} (pp : 0 < p) (up : p ≤ 1) (pe : 0 < ε)
    (room : 0 < 1 - r - tolerance ε / 4)
    (fin : six Q R long W μ ν / ENNReal.ofReal E ≠ ∞)
    (hy : y ∈ Icc 0 L)
    (tests : ∀ right, SpanTest r ε
      (normalized E (baseCost Q R full W μ d) / p / 2 + ε) E
      (spanCost Q R long W μ ν d (min y (remote L right)) (max y (remote L right)))) :
    Transition.Spans p (normalized E (baseCost Q R full W μ d) + 2 * ε)
      (normalized E (peakCost Q R long W μ d + returnCost Q R long ν d) /
        (1 - r - tolerance ε / 4)) := by
  have part : peakCost Q R long W μ d + returnCost Q R long ν d ≤ six Q R long W μ ν := by
    unfold six peakCost returnCost
    cases d
    · exact add_le_add (le_add_left (le_add_left le_rfl)) (le_add_right le_rfl)
    exact add_le_add (le_add_left (le_add_right le_rfl)) (le_add_left le_rfl)
  obtain ⟨l,h⟩ := remote_order hy
  have k := normal_sum (span_split Q R long W μ ν d l h)
    (ne_top_of_le_ne_top fin (ENNReal.div_le_div_right part _))
  have left := tests false
  have right := tests true
  rw [min_eq_right l, max_eq_left l] at left
  rw [min_eq_left h, max_eq_right h] at right
  refine rescale pp up ENNReal.toReal_nonneg pe ENNReal.toReal_nonneg room ?_
  intro a
  have pa : 0 < a := add_pos_of_nonneg_of_pos
    (div_nonneg (div_nonneg ENNReal.toReal_nonneg pp.le) (by norm_num)) pe
  have total := mul_le_mul_of_nonneg_left k (mul_pos pa (price_pos pa)).le
  unfold SpanTest at left right
  unfold a at *
  linarith only [total,left,right]

end SquarePacking.WastedSpace.Transition
