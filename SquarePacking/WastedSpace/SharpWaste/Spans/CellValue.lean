module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CappedPairs
public import SquarePacking.WastedSpace.SharpWaste.Spans.PeakCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A function on the open entering cells

Both the peak budget and the profile discrepancy are paid at the
second entering label. Disjointness makes evaluation exact.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {A : Type} [AddCommMonoid A] {W : ℝ} {S : Finset ℤ}

def cellValue (W : ℝ) (v : ↥S → ℝ → A) (y : ℝ) :=
  ∑ i : ↥S, (labels W i).indicator (v i) y

theorem cell_eval (pw : 0 < W) (v : ↥S → ℝ → A)
    {i : ↥S} {y : ℝ} (hy : y ∈ labels W i) : cellValue W v y = v i y := by
  unfold cellValue
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hy]
  exact fun j _ ne => indicator_of_notMem
    (disjoint_left.mp (labels_disjoint pw (fun e => ne (Subtype.ext e.symm))) hy) _

theorem cell_measurable [MeasurableSpace A] [MeasurableAdd₂ A]
    {v : ↥S → ℝ → A} (mv : ∀ i, Measurable (v i)) : Measurable (cellValue W v) :=
  Finset.measurable_fun_sum _ fun i _ => (mv i).indicator measurableSet_Ioo

theorem cell_nonneg {v : ↥S → ℝ → ℝ} (nv : ∀ i t, 0 ≤ v i t) (y : ℝ) :
    0 ≤ cellValue W v y :=
  Finset.sum_nonneg fun i _ => indicator_nonneg (fun z _ => nv i z) _

theorem cell_integral {v : ↥S → ℝ → ℝ≥0∞} (mv : ∀ i, Measurable (v i)) :
    (∫⁻ z, cellValue W v z) = ∑ i : ↥S, ∫⁻ z in labels W i, v i z := by
  unfold cellValue
  have m (i : ↥S) : MeasurableSet (labels W i) := measurableSet_Ioo
  rw [lintegral_finsetSum _ (fun i _ => (mv i).indicator (m i))]
  simp_rw [lintegral_indicator (m _)]

theorem cell_constant (pw : 0 < W) {c : ↥S → ℝ} (nc : ∀ i, 0 ≤ c i) :
    (∫⁻ z, ENNReal.ofReal (cellValue W (fun i _ => c i) z)) =
      ENNReal.ofReal (∑ i : ↥S, W * c i) := by
  unfold cellValue
  have nn (z : ℝ) (i : ↥S) : 0 ≤ (labels W i).indicator (fun _ => c i) z :=
    indicator_nonneg (fun _ _ => nc i) _
  simp_rw [show ∀ z, ENNReal.ofReal (∑ i : ↥S, (labels W i).indicator (fun _ => c i) z) =
    ∑ i : ↥S, ENNReal.ofReal ((labels W i).indicator (fun _ => c i) z) from
    fun z => ENNReal.ofReal_sum_of_nonneg (fun i _ => nn z i)]
  have m (i : ↥S) : MeasurableSet (labels W i) := measurableSet_Ioo
  rw [lintegral_finsetSum _ (fun i _ =>
    ((measurable_const (a := c i)).indicator (m i)).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg pw.le (nc i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq (z : ℝ) : ENNReal.ofReal ((labels W i).indicator (fun _ => c i) z) =
      (labels W i).indicator (fun _ => ENNReal.ofReal (c i)) z := by
    by_cases m : z ∈ labels W i <;> simp [m]
  simp_rw [eq]
  rw [lintegral_indicator (m i),setLIntegral_const,labels,Real.volume_Ioo,
    cell_width,ENNReal.ofReal_mul pw.le,mul_comm]

end SquarePacking.WastedSpace.SharpWaste.Spans
