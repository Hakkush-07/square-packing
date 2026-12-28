module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Change of density for selected paths

Compare both Jacobians in the original label coordinate. This
avoids differentiating either of the two sign restrictions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ s r y h H B : ℝ}
    {d : TransportDirection} {v : Point → ℝ} {D : ℝ → ℝ} {F : TransverseFlow v s}

theorem safe_exclusion (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r) (ph : 0 < h) (pb : 0 < B) (pH : 0 < H)
    {E : ℝ} (mass : (∫ z, D z) ≤ E) :
    ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (E / H + 2 * (2 * h) * E / B + E) ∧
      ∀ z ∉ X, Safe F D y h H B z := by
  obtain ⟨U,mu,cost,ok⟩ := select_neighborhoods budget.measurable budget.integrable
    budget.nonneg (by positivity : 0 < 2 * h) pb pH mass
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label hv p).continuousAt
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans mass
  refine ⟨(fun z => F.label (z,y)) ⁻¹' U,
    (c.comp (continuous_id'.prodMk continuous_const)).measurable mu,?_,fun z hz => ok _ hz⟩
  have sub : (fun z => F.label (z,y)) ⁻¹' U ⊆ F.position y '' U :=
    fun z hz => ⟨_,hz,F.position_label (z,y)⟩
  rw [ENNReal.ofReal_add (by positivity) ne]
  exact (measure_mono sub).trans ((budget.image hv mu hy).trans
    (add_le_add cost (ENNReal.ofReal_le_ofReal mass)))

theorem safe_label (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r) {S : Set ℝ} (ms : MeasurableSet S)
    (safe : ∀ z ∈ S, Safe F D y h H B z) (q : ℝ → ℝ≥0∞) :
    (∫⁻ z in S, q (F.label (z,y))) ≤ ENNReal.ofReal (1 + H) * ∫⁻ t, q t := by
  rw [← lintegral_indicator ms,← F.lintegral_section hv y,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro l
  dsimp only
  by_cases m : F.position y l ∈ S
  · rw [indicator_of_mem m,F.label_position]
    have le := (safe _ m).1
    rw [F.label_position] at le
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      linarith [(abs_le.mp (budget.jac l y hy)).2])) _
  rw [indicator_of_notMem m,mul_zero]
  exact zero_le

theorem safe_marginal (budget : EntryBudget tile δ d F r D) (hv : ContDiff ℝ 1 v)
    (hy : y ∈ Icc s r) {S : Set ℝ} (ms : MeasurableSet S)
    (safe : ∀ z ∈ S, Safe F D y h H B z) (nn : 0 ≤ H) (small : H ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc s r) (q : ℝ → ℝ≥0∞) :
    (∫⁻ z in S, q (move F y t z)) ≤ ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, q z := by
  rw [← lintegral_indicator ms,← F.lintegral_section hv y,← F.lintegral_section hv t q,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro l
  dsimp only
  by_cases m : F.position y l ∈ S
  · simp only [indicator_of_mem m,move,F.label_position,← mul_assoc]
    have le := (safe _ m).1
    rw [F.label_position] at le
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hi : F.jacobian y l ≤ 1 + H := by linarith [(abs_le.mp (budget.jac l y hy)).2]
    have lo : 1 / 2 ≤ F.jacobian t l := by linarith [(abs_le.mp (budget.jac l t ht)).1]
    nlinarith [(abs_le.mp (budget.jac l t ht)).1]
  rw [indicator_of_notMem m,mul_zero]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Spans
