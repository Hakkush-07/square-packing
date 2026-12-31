module

public import SquarePacking.SquareCovering.Sharp.BoxDefect
public import SquarePacking.WastedSpace.SharpWaste.DiagonalPacking
import Mathlib.Tactic.Linarith

/-! # Lifting bounded tests from a point covered once to all whole tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {R : ℝ}

/-- Both the vertical and horizontal unit factors agree with the single
tile when it is the only interior at the point. -/
theorem single_factor (tile : ι → UnitSquare) {p : Point} {i : ι}
    (hi : p ∈ (tile i).openTile) (unique : ∀ j, p ∈ (tile j).openTile → j = i) :
    axialPhase tile p = (tile i).verticalPhase p := by
  rw [axialPhase, tsum_eq_single i]
  · rw [tileForward, indicator_of_mem hi]
    rfl
  exact fun j hj => indicator_of_notMem (fun h => hj (unique j h)) _

/-- The multiplicity error at a point of multiplicity m is at most
(1+m)C for m ≠ 1. In particular it is at most 3C times the defect. -/
theorem point_test (s : Finset ι) {p : Point} (cover : ∀ i, p ∈ (tile i).openTile → i ∈ s)
    {u : ℂ} {v : ι → ℂ} {C : ℝ} (hu : ‖u‖ ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)
    (agree : ∀ i, p ∈ (tile i).openTile → (∀ j, p ∈ (tile j).openTile → j = i) → u = v i) :
    ‖u - ∑ i ∈ s, (tile i).openTile.indicator (fun _ => v i) p‖ ≤ 3 * C * defect tile s p := by
  classical
  let a := s.filter (fun i => p ∈ (tile i).openTile)
  have mem (i) : i ∈ a ↔ p ∈ (tile i).openTile :=
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨cover i h, h⟩⟩
  have eq {E : Type} [AddCommMonoid E] (w : ι → E) :
      (∑ i ∈ s, (tile i).openTile.indicator (fun _ => w i) p) = ∑ i ∈ a, w i := by
    rw [← Finset.sum_subset (show a ⊆ s from Finset.filter_subset _ _) (fun i _ hn =>
      indicator_of_notMem (mt (mem i).mpr hn) _)]
    exact Finset.sum_congr rfl fun i hi => indicator_of_mem ((mem i).mp hi) _
  rw [eq, defect, selectedDensity, eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have nn := (norm_nonneg _).trans hu
  by_cases one : a.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have h (j) : p ∈ (tile j).openTile ↔ j = i := (mem j).symm.trans (by simp [hi])
    rw [agree i ((h i).mpr rfl) (fun j => (h j).mp), hi]
    simp
  apply (norm_sub_le ..).trans
  apply (add_le_add hu ((norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => hv i)))).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have cost : 1 + (a.card : ℝ) ≤ 3 * |1 - (a.card : ℝ)| := by
    by_cases z : a.card = 0
    · norm_num [z]
    have m : (2 : ℝ) ≤ a.card := by exact_mod_cast (show 2 ≤ a.card by omega)
    rw [abs_of_nonpos (by linarith : 1 - (a.card : ℝ) ≤ 0)]
    linarith
  linarith only [mul_le_mul_of_nonneg_right cost nn]

theorem integral_test (s : Finset ι)
    (cover : ∀ p ∈ box 0 R, ∀ i, p ∈ (tile i).openTile → i ∈ s)
    {f : Point → ℂ} {g : ι → Point → ℂ} {C : ℝ}
    (fi : Integrable f) (gi : ∀ i, Integrable (g i))
    (fo : ∀ p ∉ box 0 R, f p = 0) (go : ∀ i, ∀ p ∉ box 0 R, g i p = 0)
    (hu : ∀ p, ‖f p‖ ≤ C) (hv : ∀ i p, ‖g i p‖ ≤ C)
    (agree : ∀ p i, p ∈ (tile i).openTile → (∀ j, p ∈ (tile j).openTile → j = i) → f p = g i p) :
    ‖∫ p in box 0 R, f p‖ ≤ (∑ i ∈ s, ‖∫ p in (tile i).openTile, g i p‖) +
      3 * C * ∫ p in box 0 R, defect tile s p := by
  let b (i) := (tile i).openTile.indicator (g i)
  let B p := ∑ i ∈ s, b i p
  have bi i (_ : i ∈ s) : Integrable (b i) :=
    (gi i).indicator (tile i).isOpen_openTile.measurableSet
  have eq : (∫ p, B p) = ∑ i ∈ s, ∫ p in (tile i).openTile, g i p := by
    unfold B
    rw [integral_finsetSum s bi]
    exact Finset.sum_congr rfl fun i _ => integral_indicator (tile i).isOpen_openTile.measurableSet
  have cmp : ‖(∫ p, f p) - ∫ p, B p‖ ≤ 3 * C * ∫ p in box 0 R, defect tile s p := by
    rw [← integral_sub fi (integrable_finsetSum s bi), ← integral_indicator (measurableSet_box ..),
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le (((int_defect tile s R).integrable_indicator
      (measurableSet_box ..)).const_mul _)
    apply ae_of_all
    intro p
    by_cases h : p ∈ box 0 R
    · rw [indicator_of_mem h]
      have e := point_test s (cover p h) (hu p) (v := fun i => g i p)
        (fun i => hv i p) (agree p)
      have same i : (tile i).openTile.indicator (fun _ => g i p) p = b i p := by
        by_cases hit : p ∈ (tile i).openTile <;> simp [b, hit]
      simp_rw [same] at e
      exact e
    have zero : (∑ i ∈ s, b i p) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hit : p ∈ (tile i).openTile <;> simp [b, hit, go i p h]
    rw [zero, fo p h, indicator_of_notMem h]
    simp
  have ef : (box 0 R).indicator f = f := by
    ext p
    by_cases h : p ∈ box 0 R <;> simp [h, fo]
  rw [← integral_indicator (measurableSet_box ..), ef]
  rw [eq] at cmp
  apply le_trans _ (add_le_add (norm_sum_le ..) cmp)
  exact (norm_le_norm_sub_add ..).trans_eq (add_comm ..)

end SquarePacking.SquareCovering.Sharp
