module

public import SquarePacking.WastedSpace.BelowInteger.Vertical
public import SquarePacking.WastedSpace.SharpWaste.Spans.RatioLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both phase increments with a shortfall-dependent height allowance

The area estimate costs O(q x⁴⁴) at accuracy 1/(2x²). Removing q x²³/2
heights therefore excludes only O(x²¹) lines, a vanishing fraction of
q x³⁰ when q x⁹ tends to infinity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

theorem phase_sections {M A η ρ : ℝ} (hm : 1 ≤ M) (pa : 0 < A)
    (ph : 0 < η) (sh : η ≤ 1) (pr : 0 < ρ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop, ∀ {q : ℝ}, 0 < q → q ≤ 1 → B ≤ q * x ^ 9 →
    ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)), P.waste ≤ M * q * x ^ 18 →
      ∀ {δ h : ℝ}, 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → |h| ≤ x ^ 12 →
      ∀ d : TransportDirection,
      ∃ U : Set ℝ, volume U ≤ ENNReal.ofReal (ρ * (q * x ^ 30)) ∧
      ∀ y ∈ Icc 0 (q * x ^ 30), y ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (q * x ^ 23 / 2) ∧
        ∀ t ∈ Icc 0 (q * x ^ 30), t ∉ V → magnitude P.pinwheelCompletion δ d (y,t) ∈
          Icc (η / x ^ 12) (A / x ^ 12) → ∀ s ∈ ({h, -h} : Set ℝ),
          crossError P.pinwheelCompletion δ d y t s ≤ 1 / x ^ 2 := by
  let α := η / 4
  have pα : 0 < α := by unfold α; positivity
  have sα : α ≤ 1 / 4 := by unfold α; linarith
  have pm := zero_lt_one.trans_le hm
  obtain ⟨K,pk,flat⟩ := flat_columns hm pα
  obtain ⟨C,pc,ratio⟩ := column_ratio
  refine ⟨max 1 (8 * C * M / (α * ρ)),le_max_left ..,?_⟩
  filter_upwards [flat,ratio_limits (K := K) (half_pos pr) pa ph,
    eventually_ge_atTop (4 * Real.pi * A ^ 2),eventually_ge_atTop (1 : ℝ)]
    with x go scales far hx
  intro q pq sq enough n P low δ h lo cap step d
  obtain ⟨big,pay⟩ := max_le_iff.mp enough
  have px := zero_lt_one.trans_le hx
  have hp := lt_of_lt_of_le (by positivity : 0 < 1 / x ^ 2) lo
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  obtain ⟨len,cut,hi,_⟩ := scales lo
  let L := q * x ^ 30
  let Q := sectionBoard P d
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨X,_,cx,ok⟩ := go pq sq big Q low cut cap
  have sd : 1 / x ^ 12 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hx)
  have st : 1 / (2 * x ^ 2) ≤ 1 :=
    div_le_self zero_le_one (by linarith [one_le_pow₀ hx (n := 2)])
  have pos : 0 < q * x ^ 23 / 2 := by positivity
  obtain ⟨Y,_,cy,good⟩ := ratio Q hl (by positivity) sd pα sα hp hs (by positivity) st
    (by simpa using step : |h| ≤ 1 / (1 / x ^ 12)) pos
  have width : volume Y ≤ ENNReal.ofReal (ρ / 2 * L) := by
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr pos).ne'
      ENNReal.ofReal_ne_top).mp
    apply cy.trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have cost : Q.waste ≤ M * q * x ^ 18 := low
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost pc.le)
      (by positivity)).trans
    unfold L
    field_simp
    linarith only [(div_le_iff₀ (by positivity : 0 < α * ρ)).mp pay]
  refine ⟨X ∪ Y,?_,?_⟩
  · apply (measure_union_le ..).trans ((add_le_add cx width).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold L
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left len pq.le])
  intro y hy uy
  obtain ⟨V,mv,cv,ctrl⟩ := good y (fun m => uy (.inr m))
  have pres := time_preserving L d
  refine ⟨timeCoord L d ⁻¹' V,pres.measurable mv,?_,?_⟩
  · rw [pres.measure_preimage mv.nullMeasurableSet]
    exact cv
  intro t ht out band s hs'
  have ht' : timeCoord L d t ∈ Icc 0 L := by
    cases d
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have eq : coords L d (y,t) = (y,timeCoord L d t) := by cases d <;> rfl
  have box : (y,timeCoord L d t) ∈ box 0 L := by
    have yr : y ∈ Icc 0 L := hy
    exact ⟨⟨by change 0 - L ≤ y; linarith [yr.1],by simpa using yr.2⟩,
      ⟨by change 0 - L ≤ _; linarith [ht'.1],by simpa using ht'.2⟩⟩
  rw [coords_error P hl,eq]
  apply le_trans (ctrl _ out box (ok y hy (fun m => uy (.inl m)) _ ht') hi _ (orient d s) _)
  · field_simp
    linarith only [far.trans (le_self_pow₀ hx (by decide : 10 ≠ 0))]
  · rw [← eq,coords_cap]
    rw [← div_eq_mul_one_div,← div_eq_mul_one_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith : 3 * (η / 4) ≤ η)
      (by positivity)).trans band.1,band.2⟩
  cases d
  · exact hs'
  · simp only [mem_insert_iff,mem_singleton_iff] at hs'
    rcases hs' with rfl|rfl <;> simp [orient]

end SquarePacking.WastedSpace.BelowInteger
