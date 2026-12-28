module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy of the end margins and the unstable heights

On a board of side q x³⁰, an extra set of length up to q x²³ can be removed after choosing
the line, with both endpoint buffers and a full travel allowance
of q x²¹. All three widths are negligible on the q x²⁴ scale.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

variable {f w : ℝ → ℝ} {x T η σ : ℝ} {V : Set ℝ}

theorem line_margins_on (pt : 0 < T) (ph : 0 < η) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {q : ℝ}, 0 < q → 1 ≤ q * x ^ 23 →
    ∀ {f w : ℝ → ℝ}, RegularLine f w (T / x ^ 12) (q * x ^ 30) →
      ∀ V : Set ℝ, MeasurableSet V → volume V ≤ ENNReal.ofReal (q * x ^ 23) →
      ∃ X : Set ℝ, MeasurableSet X ∧
        ENNReal.ofReal ((T / x ^ 12) ^ 2) * volume X ≤ ENNReal.ofReal (σ * q) ∧
        ∀ t ∈ Icc (-2) (q * x ^ 30 + 2), t ∉ X →
          t ∈ Icc (q * x ^ 21) (q * x ^ 30 - q * x ^ 21) ∧ t ∉ V ∧
          ∀ z, |z - t| ≤ q * x ^ 21 → |f z - f t| ≤ η / x ^ 12 / 4 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (T ^ 2 * (8 * T / η + 7) / σ)] with x hx large
  intro q pq big f w r V mv size
  have px := zero_lt_one.trans_le hx
  have n : 0 ≤ q * x ^ 21 := by positivity
  have small : q * x ^ 21 ≤ q * x ^ 23 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) pq.le
  obtain ⟨Y,my,by',out⟩ := r.stable (by positivity : 0 < η / x ^ 12)
    (by positivity : 0 ≤ q * x ^ 21)
  let A := Icc (-2) (q * x ^ 21)
  let B := Icc (q * x ^ 30 - q * x ^ 21) (q * x ^ 30 + 2)
  refine ⟨(Y ∪ V) ∪ (A ∪ B),(my.union mv).union
    (measurableSet_Icc.union measurableSet_Icc),?_,?_⟩
  · have len : volume ((Y ∪ V) ∪ (A ∪ B)) ≤ ENNReal.ofReal ((8 * T / η + 7) * (q * x ^ 23)) := by
      have ends : volume (A ∪ B) ≤ ENNReal.ofReal (6 * (q * x ^ 23)) := by
        refine (measure_union_le _ _).trans ?_
        unfold A B
        rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      refine (measure_union_le _ _).trans (le_trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add by' size)) ends) ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 8 * (q * x ^ 21) * (T / x ^ 12) / (η / x ^ 12) =
        8 * T / η * (q * x ^ 21) by field_simp]
      linarith only [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 8 * T / η)]
    apply (mul_le_mul_right len _).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (T / x ^ 12) ^ 2 * ((8 * T / η + 7) * (q * x ^ 23)) =
      T ^ 2 * (8 * T / η + 7) / x * q by field_simp]
    apply mul_le_mul_of_nonneg_right _ pq.le
    exact (div_le_iff₀ px).mpr (by linarith [(div_le_iff₀ ps).mp large])
  intro t ht h
  have lo : q * x ^ 21 ≤ t := le_of_not_ge fun l => h (.inr (.inl ⟨ht.1,l⟩))
  have hi : t ≤ q * x ^ 30 - q * x ^ 21 := le_of_not_ge fun l => h (.inr (.inr ⟨l,ht.2⟩))
  exact ⟨⟨lo,hi⟩,fun m => h (.inl (.inr m)),out _ fun m => h (.inl (.inl m))⟩

theorem line_margins (pt : 0 < T) (ph : 0 < η) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {f w : ℝ → ℝ}, RegularLine f w (T / x ^ 12) (x ^ 30) →
      ∀ V : Set ℝ, MeasurableSet V → volume V ≤ ENNReal.ofReal (x ^ 23) →
      ∃ X : Set ℝ, MeasurableSet X ∧
        ENNReal.ofReal ((T / x ^ 12) ^ 2) * volume X ≤ ENNReal.ofReal σ ∧
        ∀ t ∈ Icc (-2) (x ^ 30 + 2), t ∉ X →
          t ∈ Icc (x ^ 21) (x ^ 30 - x ^ 21) ∧ t ∉ V ∧
          ∀ z, |z - t| ≤ x ^ 21 → |f z - f t| ≤ η / x ^ 12 / 4 := by
  filter_upwards [line_margins_on pt ph ps,eventually_ge_atTop (1 : ℝ)] with x pick hx
  intro f w
  have h := pick (q := 1) one_pos (by rw [one_mul]; exact one_le_pow₀ hx) (f := f) (w := w)
  simpa only [one_mul,mul_one] using h

end SquarePacking.WastedSpace.SharpWaste.Spans
