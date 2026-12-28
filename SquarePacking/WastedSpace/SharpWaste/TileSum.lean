module

public import SquarePacking.WastedSpace.SharpWaste.AxialPhase
public import SquarePacking.WastedSpace.SharpWaste.ReferenceAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing errors over whole tiles

Work with any finite selection from a plane packing. Each selected
interior has area one, so summing the tile weights is exactly integration
of the corresponding density.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

def selectedDensity (tile : ι → UnitSquare) (s : Finset ι) (w : ι → ℝ) (p : Point) : ℝ :=
  ∑ i ∈ s, (tile i).openTile.indicator (fun _ => w i) p

theorem selectedDensity_nonneg (tile : ι → UnitSquare) (s : Finset ι)
    {w : ι → ℝ} (hn : ∀ i, 0 ≤ w i) (p : Point) : 0 ≤ selectedDensity tile s w p :=
  Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => hn i) _

theorem selectedDensity_inside
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {s : Finset ι} (w : ι → ℝ) {i : ι} (hi : i ∈ s) {p : Point} (hp : p ∈ (tile i).openTile) :
    selectedDensity tile s w p = w i := by
  unfold selectedDensity
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
    indicator_of_notMem (fun h => disjoint_left.mp (hd hj) h hp) _), indicator_of_mem hp]

theorem integral_selectedDensity (tile : ι → UnitSquare) (s : Finset ι) (w : ι → ℝ) :
    Integrable (selectedDensity tile s w) ∧
    (∫ p, selectedDensity tile s w p) = ∑ i ∈ s, w i := by
  have hi (i) (_ : i ∈ s) :
      Integrable ((tile i).openTile.indicator (fun _ => w i)) :=
    (integrableOn_const (by simp)).integrable_indicator (tile i).isOpen_openTile.measurableSet
  refine ⟨integrable_finsetSum s hi, ?_⟩
  unfold selectedDensity
  rw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (tile i).isOpen_openTile.measurableSet, setIntegral_const,
    measureReal_def, (tile i).volume_openTile, ENNReal.toReal_one, one_smul]

/-- A sum over the whole tiles is paid for by the first moment on a larger square. -/
theorem sum_angleError_le (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (β : ℝ) {z : Point} {r : ℝ}
    (inside : ∀ i ∈ s, (tile i).closedTile ⊆ box z r) :
    ∑ i ∈ s, |(tile i).signedAngle - β| ≤ ∫ p in box z r, angleError tile β p := by
  let w := fun i => |(tile i).signedAngle - β|
  obtain ⟨hi, eq⟩ := integral_selectedDensity tile s w
  rw [← eq, ← integral_indicator (measurableSet_box z r)]
  apply integral_mono hi (((integrableOn_angleError hd β z r).1).integrable_indicator
    (measurableSet_box z r))
  intro p
  by_cases h : ∃ i ∈ s, p ∈ (tile i).openTile
  · obtain ⟨i, hs, hp⟩ := h
    rw [selectedDensity_inside hd w hs hp,
      indicator_of_mem (inside i hs ((tile i).openTile_subset_closedTile hp)),
      angleError_of_mem hd β hp]
  · push Not at h
    rw [selectedDensity, Finset.sum_eq_zero (fun i hi => indicator_of_notMem (h i hi) _)]
    exact indicator_nonneg (fun p _ => angleError_nonneg hd β p) _

/-- Indicate gaps using interiors, so this includes the area-zero tile boundaries. -/
def gaps (tile : ι → UnitSquare) : Set Point := (⋃ i, (tile i).openTile)ᶜ

theorem measurable_gaps (tile : ι → UnitSquare) : MeasurableSet (gaps tile) :=
  (isOpen_iUnion fun i => (tile i).isOpen_openTile).measurableSet.compl

theorem drift_le_cost (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (p : Point) (cover : ∀ i, p ∈ (tile i).openTile → i ∈ s) :
    lineDrift tile s p ≤ (gaps tile).indicator (fun _ => (1 : ℝ)) p +
      selectedDensity tile s (fun i => |(tile i).angle|) p := by
  by_cases h : ∃ i, p ∈ (tile i).openTile
  · obtain ⟨i, hp⟩ := h
    rw [drift_inside hd (cover i hp) hp, selectedDensity_inside hd _ (cover i hp) hp]
    apply le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => zero_le_one) _)
    have hcos := Real.abs_cos_sub_cos_le (tile i).angle 0
    rw [Real.cos_zero, sub_zero] at hcos
    linarith [(abs_le.mp hcos).1]
  · rw [drift_outside (fun i _ => not_exists.mp h i),
      indicator_of_mem (show p ∈ gaps tile from fun hp => h (mem_iUnion.mp hp))]
    exact le_add_of_nonneg_right (selectedDensity_nonneg tile s (fun _ => abs_nonneg _) p)

end SquarePacking.WastedSpace.SharpWaste
