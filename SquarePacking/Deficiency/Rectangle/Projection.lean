module

public import SquarePacking.Deficiency.Rectangle.Extension
public import SquarePacking.Geometry.OrientationEnergy

/-! # A first moment paid for by height and waste

Column maxima have an integral bounded by total waste. Only the original
height multiplies this integral, even after extending the board to a square.
-/

public section

open Set MeasureTheory

namespace SquarePacking.Deficiency.Rectangle

/-- The integral of the raw inclination, for a rectangle of any aspect ratio. -/
theorem first_moment :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {a b : ℝ} (P : Packing (Fin m) a b), 0 ≤ a → 0 ≤ b →
      ∑ i, (P.tile i).inclination ≤ C * P.waste * b := by
  obtain ⟨C, pc, lines⟩ := exists_lineInclination_budget.{0}
  refine ⟨C, pc, ?_⟩
  intro m a b P ha hb
  have hv := P.volume_pinwheelCompletion_uncovered ha
  obtain ⟨ic, _, cost⟩ := lines _ P.pinwheelCompletion (P.pinwheelCompletion_disjoint ha hb)
    (rect a b) (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted
    (hv ▸ ENNReal.ofReal_ne_top)
  rw [hv, ENNReal.toReal_ofReal (P.waste_nonneg ha hb)] at cost
  let column := lineInclination P.pinwheelCompletion Prod.fst
  have budget : (∫ x, column x) ≤ C * P.waste :=
    (le_add_of_nonneg_right (integral_nonneg fun y =>
      lineInclination_nonneg P.pinwheelCompletion Prod.snd y)).trans cost
  let row := (Icc (0 : ℝ) b).indicator fun _ => (1 : ℝ)
  have ir : Integrable row :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  let w := fun i => (P.tile i).inclination
  calc
    _ = ∫ p, P.weightDensity w p := (P.integral_weightDensity w).symm
    _ ≤ ∫ p : Point, column p.1 * row p.2 := by
      apply integral_mono (P.integrable_weightDensity w) (ic.mul_prod ir)
      intro p
      change P.weightDensity w p ≤ column p.1 * row p.2
      by_cases hit : ∃ i, p ∈ (P.tile i).openTile
      · obtain ⟨i, hi⟩ := hit
        have hy := Ioo_subset_Icc_self (P.openTile_subset i hi).2
        rw [P.weightDensity_of_mem _ hi, show row p.2 = 1 from indicator_of_mem hy _, mul_one]
        exact inclination_le_lineInclination P.pinwheelCompletion Prod.fst (i := Sum.inl i)
          ((P.tile i).openTile_subset_closedTile hi)
      rw [P.weightDensity_of_outside _ (not_exists.mp hit)]
      exact mul_nonneg (lineInclination_nonneg _ _ _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = (∫ x, column x) * ∫ y, row y := integral_prod_mul column row
    _ ≤ _ := by
      unfold row
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le hb, sub_zero]
      exact mul_le_mul_of_nonneg_right budget hb

end SquarePacking.Deficiency.Rectangle
