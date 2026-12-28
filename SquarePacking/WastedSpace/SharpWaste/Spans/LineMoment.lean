module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small moment cutoff chosen before the board

Truncating the magnitude, instead of restricting the integral to its
small values, also controls the size of the supports of both masks.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

def smallMoment (g : ℝ → ℝ) (h : ℝ) := ∫⁻ t, ENNReal.ofReal (min (g t) h ^ 2)

theorem moment_sections {M q σ : ℝ} (hm : 1 ≤ M) (pq : 0 < q) (ps : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ} {δ : ℝ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * x ^ 30) ∧ ∀ y ∉ X,
        smallMoment (fun t => magnitude P.pinwheelCompletion δ d (y,t)) (η / x ^ 12) ≤
          ENNReal.ofReal σ := by
  obtain ⟨C,pc,moment⟩ := straight_section_moments M hm
  obtain ⟨_,_,_,_,_,_,im⟩ := smoothed_moment_bound
  let l := min 1 (q * σ / (2 * C))
  have pl : 0 < l := lt_min one_pos (by positivity)
  have ul : l ≤ 1 := min_le_left ..
  have fee : l * (2 * C) ≤ q * σ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨l ^ 2,by positivity,pow_le_one₀ pl.le ul,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 24 ≠ 0)).eventually (eventually_ge_atTop (1 / l))]
    with x hx large
  intro n δ P low hp hs d
  have px := zero_lt_one.trans_le hx
  have pm := zero_lt_one.trans_le hm
  have hl : 0 ≤ x ^ 30 := by positivity
  let g := fun p => ‖capField P.pinwheelCompletion δ p‖
  have cg : Continuous g := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).1.norm
  have it : Integrable (fun p => min (g p) (l ^ 2 / x ^ 12) ^ 2) := by
    rw [show l ^ 2 / x ^ 12 = (l / x ^ 6) ^ 2 by rw [div_pow,← pow_mul]]
    exact ((im P hl low (by positivity) hp hs).2.2 (by positivity)).1
  have a := @moment n (x ^ 2) (one_le_pow₀ hx)
  rw [show (x ^ 2) ^ 15 = x ^ 30 by rw [← pow_mul],
    show (x ^ 2) ^ 9 = x ^ 18 by rw [← pow_mul],
    show (x ^ 2) ^ 6 = x ^ 12 by rw [← pow_mul],
    show (x ^ 2) ^ 3 = x ^ 6 by rw [← pow_mul]] at a
  have bound := (a P low hp hs).2 pl ul
  have price : C * (l * x ^ 30 + x ^ 6) ≤ q * x ^ 30 * σ := by
    have lt : x ^ 6 ≤ l * x ^ 30 := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pl).mp large)
        (by positivity : 0 ≤ x ^ 6)]
    linarith only [mul_le_mul_of_nonneg_left lt pc.le,mul_le_mul_of_nonneg_right fee
      (by positivity : 0 ≤ x ^ 30)]
  obtain ⟨X,_,size,good⟩ := line_cuts ((cg.min continuous_const).pow 2)
    (fun _ => sq_nonneg _) it ps (bound.trans price) d
  exact ⟨X,size,fun y hy => (good y hy).2.2⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
