module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transporting boundary widths between sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

/-- Charge stretch only where both ends lie on the physical sections. -/
theorem TransversePair.arrival_width (h : TransversePair F G) (a b : ℝ)
    {X B : Set ℝ} (mx : MeasurableSet X) (mb : MeasurableSet B) :
    volume (carryX F G a b '' (X ∩ B)) ≤ volume B + ∫⁻ z in X, carryDistortion F G a b z := by
  have bound (z) : ENNReal.ofReal |carryRate F G a b z| ≤ 1 + carryDistortion F G a b z := by
    rw [carryDistortion,abs_of_pos (carry_positive ..),← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (carryRate F G a b z - 1)])
  rw [← setLIntegral_one,lintegral_image_eq_lintegral_abs_deriv_mul
    (f' := carryRate F G a b) (mx.inter mb)
    (fun z _ => (h.carry_derivative a b z).hasDerivWithinAt) (h.carry_mono a b).injective.injOn]
  simp only [mul_one]
  apply (lintegral_mono bound).trans
  rw [lintegral_add_left measurable_const,setLIntegral_one]
  exact add_le_add (measure_mono inter_subset_right) (lintegral_mono_set inter_subset_left)

/-- Paying for both ends of the cut and the two walls. Here a start
is on the board, but its full window might run beyond the edge. -/
def outerStrips (L y l : ℝ) (e : ℝ → ℝ) :=
  (Icc 0 (e 0) ∪ Icc (L - e L - l) L) ∪ Icc (y - e y - l) (y + e y)

theorem outerStrips_measurable (L y l : ℝ) (e : ℝ → ℝ) : MeasurableSet (outerStrips L y l e) :=
  (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc

theorem outerStrips_volume (L y : ℝ) {l : ℝ} (nl : 0 ≤ l) {e : ℝ → ℝ} (ne : ∀ q, 0 ≤ e q) :
    volume (outerStrips L y l e) ≤ ENNReal.ofReal (e 0 + e L + 2 * e y + 2 * l) := by
  apply (measure_union_le ..).trans
  apply (add_le_add (measure_union_le ..) le_rfl).trans
  rw [Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,sub_zero,
    ← ENNReal.ofReal_add (ne 0) (by linarith [ne L]),
    ← ENNReal.ofReal_add (by linarith [ne 0,ne L]) (by linarith [ne y])]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem away_from_strips {x L y l : ℝ} {e : ℝ → ℝ} (pos : x ∈ Icc 0 L)
    (out : x ∉ outerStrips L y l e) :
    x ∈ Ioo (e 0) (L - e L - l) ∧ (x < y - e y - l ∨ y + e y < x) := by
  refine ⟨⟨lt_of_not_ge fun h => out (.inl (.inl ⟨pos.1,h⟩)),
    lt_of_not_ge fun h => out (.inl (.inr ⟨h,pos.2⟩))⟩,?_⟩
  exact or_iff_not_imp_left.mpr fun h =>
    lt_of_not_ge fun k => out (.inr ⟨le_of_not_gt h,k⟩)

end SquarePacking.WastedSpace.SharpWaste.Gap
