module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sections clear of high tiles and a separated span
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Both coordinate projections of high tiles, including fixed
margins, have width O(L^(4/5)). -/
theorem projection_width {M c : ℝ} (pm : 0 < M) (pc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ {x : ℝ}, 0 < x → ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
      P.waste ≤ M * x ^ 18 → ∀ j, ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (D * x ^ 24) ∧
      ∀ y ∉ X, Clear P.tile j (c / x ^ 6) y := by
  obtain ⟨C,hc,lines⟩ := exists_lineInclination_budget.{0}
  refine ⟨13 * C * M / c,by positivity,?_⟩
  intro x px n P waste j
  have hl : 0 ≤ x ^ 30 := by positivity
  have hd := P.pinwheelCompletion_disjoint hl hl
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol.le
  obtain ⟨ix,iy,ib⟩ := lines _ _ hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted fin
  rw [vol,ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at ib
  have h : Integrable (lineInclination P.pinwheelCompletion (transverse j)) ∧
      (∫ t, lineInclination P.pinwheelCompletion (transverse j) t) ≤ C * P.waste := by
    cases j
    · exact ⟨ix,(le_add_of_nonneg_right
        (integral_nonneg (lineInclination_nonneg _ _))).trans ib⟩
    · exact ⟨iy,(le_add_of_nonneg_left
        (integral_nonneg (lineInclination_nonneg _ _))).trans ib⟩
  obtain ⟨X,mx,sx,good⟩ := margin _ hd j (show 0 < c / x ^ 6 by positivity) h.1
  refine ⟨X,mx,sx.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · apply le_trans (b := 13 * (C * (M * x ^ 18)) / (c / x ^ 6))
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.2.trans (mul_le_mul_of_nonneg_left waste hc.le))
          (by norm_num)) (by positivity)
    field_simp
    norm_num
  intro y out i hit
  exact good y out (.inl i) hit

/-- At fixed positive high scale the five-unit neighborhood of all
high centers projects onto a set of vanishing relative width. -/
theorem clear_lines {M c ε : ℝ} (pm : 0 < M) (pc : 0 < c) (pe : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
      P.waste ≤ M * x ^ 18 → ∀ j, ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (ε * x ^ 30) ∧
      ∀ y ∉ X, Clear P.tile j (c / x ^ 6) y := by
  obtain ⟨D,_,get⟩ := projection_width pm pc
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually (eventually_ge_atTop (D / ε))]
    with x px large
  intro n P low j
  obtain ⟨X,mx,cx,ok⟩ := get px P low j
  refine ⟨X,mx,cx.trans (ENNReal.ofReal_le_ofReal ?_),ok⟩
  have h := (div_le_iff₀ pe).mp large
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x ^ 24 by positivity)]

/-- There is room to choose the column after the row. One of the
two interior eighths leaves a full span separated from the row band. -/
theorem distant_span {L l r : ℝ} (hl : 0 < L) (width : r - l ≤ L / 4)
    (X : Set ℝ) (cost : volume X ≤ ENNReal.ofReal (L / 16)) :
    ∃ y ∈ Icc (L / 8) (7 * L / 8), y ∉ X ∧ (y + L / 8 ≤ l ∨ r + L / 8 ≤ y) := by
  have pick (a : ℝ) : ∃ y ∈ Icc a (a + L / 8), y ∉ X := by
    by_contra! h
    have b := (measure_mono (show Icc a (a + L / 8) ⊆ X from fun _ => h _)).trans cost
    rw [Real.volume_Icc,add_sub_cancel_left,
      ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L / 16)] at b
    linarith
  rcases le_total (3 * L / 8) l with h | h
  · obtain ⟨y,⟨lo,hi⟩,out⟩ := pick (L / 8)
    exact ⟨y,⟨lo,by linarith⟩,out,.inl (by linarith)⟩
  obtain ⟨y,⟨lo,hi⟩,out⟩ := pick (3 * L / 4)
  exact ⟨y,⟨by linarith,by linarith⟩,out,.inr (by linarith)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
