module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Add the errors over the retained entering labels

Use open cells to count each abscissa at most once. Endpoints do not
affect either integral. The extra straightening error is paid once.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {W C E B : ℝ} {S : Finset ℤ}

def labels (W : ℝ) (i : ℤ) := Ioo (edge W i) (edge W (i + 1))

theorem labels_disjoint (pw : 0 < W) {i j : ℤ} (ne : i ≠ j) :
    Disjoint (labels W i) (labels W j) := by
  rw [disjoint_left]
  intro z x y
  rcases lt_or_gt_of_ne ne with h | h
  · exact x.2.not_ge ((edge_order pw h).trans y.1.le)
  exact y.2.not_ge ((edge_order pw h).trans x.1.le)

theorem label_sum (pw : 0 < W) (nc : 0 ≤ C)
    {b : ↥S → ℝ} (nn : ∀ i, 0 ≤ b i) (mass : ∑ i, b i ≤ B)
    {a : ℝ → ℝ≥0∞} (ma : Measurable a) (area : (∫⁻ y, a y) ≤ ENNReal.ofReal E)
    {u v : ↥S → ℝ → ℝ≥0∞}
    (first : ∀ i : ↥S, ∀ y ∈ labels W i, u i y ≤ ENNReal.ofReal (C * b i / W))
    (second : ∀ i : ↥S, ∀ y ∈ labels W i, v i y ≤ u i y + a y) :
    (∑ i : ↥S, ∫⁻ y in labels W i, u i y) ≤ ENNReal.ofReal (C * B) ∧
    (∑ i : ↥S, ∫⁻ y in labels W i, v i y) ≤ ENNReal.ofReal (C * B) + ENNReal.ofReal E := by
  have bound : (∑ i : ↥S, ∫⁻ y in labels W i, u i y) ≤ ENNReal.ofReal (C * B) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left mass nc))
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg nc (nn i))]
    refine Finset.sum_le_sum fun i _ => ?_
    apply (setLIntegral_mono' measurableSet_Ioo (first i)).trans_eq
    rw [setLIntegral_const,Real.volume_Ioo,cell_width,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg nc (nn i)) pw.le),div_mul_cancel₀ _ pw.ne']
  refine ⟨bound,?_⟩
  have a' : (∑ i : ↥S, ∫⁻ y in labels W i, a y) ≤ ENNReal.ofReal E := by
    have apart : (↑(Finset.univ : Finset ↥S) : Set ↥S).PairwiseDisjoint (fun i => labels W i) :=
      fun _ _ _ _ ne => labels_disjoint pw (fun h => ne (Subtype.ext h))
    rw [← lintegral_biUnion_finset apart (fun _ _ => measurableSet_Ioo) a]
    exact (setLIntegral_le_lintegral _ _).trans area
  apply le_trans _ (add_le_add bound a')
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← lintegral_add_right _ ma]
  exact setLIntegral_mono' measurableSet_Ioo (second i)

end SquarePacking.WastedSpace.SharpWaste.Spans
