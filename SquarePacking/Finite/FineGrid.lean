module

public import SquarePacking.Finite.FineGrid.Cells
public import SquarePacking.Finite.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The fine density on a rectangular board

The integer weights have denominator $10^{10}$. A corner uses inward coordinates
from both walls. A wall period starts 116 cells from the end of the board.
Each of the four corner supplements contributes separately, including in overlaps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SquarePacking.Finite.FineGrid

/-- Density with respect to area, extended by zero off the board. Flooring each
inward distance fixes a choice of values on the mesh lines, which have zero area. -/
def value (a b : ℝ) : Point → ℝ≥0∞ :=
  (rect a b).indicator fun p => ENNReal.ofReal
    ((cellWeight ⌊16 * p.1⌋₊ ⌊16 * (a - p.1)⌋₊ ⌊16 * p.2⌋₊ ⌊16 * (b - p.2)⌋₊ : ℝ) / scale)

theorem measurable_value (a b : ℝ) : Measurable (value a b) := by
  apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
  let f (d : ℕ × ℕ × ℕ × ℕ) := ENNReal.ofReal
    ((cellWeight d.1 d.2.1 d.2.2.1 d.2.2.2 : ℝ) / scale)
  apply (measurable_of_countable f).comp (f := fun p : Point =>
    (⌊16 * p.1⌋₊, ⌊16 * (a - p.1)⌋₊, ⌊16 * p.2⌋₊, ⌊16 * (b - p.2)⌋₊))
  fun_prop

theorem value_of_notMem {a b : ℝ} {p : Point} (hp : p ∉ rect a b) : value a b p = 0 :=
  indicator_of_notMem hp _

/-- Inward indices on the open cell counted from either end of an aligned board. -/
theorem cell_indices {n i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Ioo (i / 16 : ℝ) ((i + 1) / 16 : ℝ)) :
    x ∈ Icc (0 : ℝ) (n / 16) ∧ ⌊16 * x⌋₊ = i ∧ ⌊16 * (n / 16 - x)⌋₊ = n - 1 - i := by
  obtain ⟨lo, high⟩ := hx
  have sum : ((n - 1 - i : ℕ) : ℝ) + 1 + i = n := by
    exact_mod_cast (show n - 1 - i + 1 + i = n by omega)
  refine ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
    by linarith [Nat.cast_nonneg (α := ℝ) (n - 1 - i)]⟩, ?_, ?_⟩
  · exact Nat.floor_eq_on_Ico i _ ⟨by linarith, by linarith⟩
  · exact Nat.floor_eq_on_Ico (n - 1 - i) _ ⟨by linarith, by linarith⟩

/-- On the interior of each mesh cell the measure uses exactly the integer weight
at that cell, reflected from the far edges of an `nx` by `ny` mesh. -/
theorem value_on_cell {nx ny i j : ℕ} (hi : i < nx) (hj : j < ny) {p : Point}
    (hx : p.1 ∈ Ioo (i / 16 : ℝ) ((i + 1) / 16 : ℝ))
    (hy : p.2 ∈ Ioo (j / 16 : ℝ) ((j + 1) / 16 : ℝ)) :
    value (nx / 16) (ny / 16) p =
      ENNReal.ofReal ((cellWeight i (nx - 1 - i) j (ny - 1 - j) : ℝ) / scale) := by
  obtain ⟨hxB, hl, hr⟩ := cell_indices hi hx
  obtain ⟨hyB, hb, ht⟩ := cell_indices hj hy
  have hp : p ∈ rect (nx / 16) (ny / 16) := ⟨hxB, hyB⟩
  rw [value, indicator_of_mem hp, hl, hr, hb, ht]

private theorem cellWeight_bounded : ∃ M, ∀ l r b t, cellWeight l r b t ≤ M := by
  obtain ⟨C, hC⟩ := _root_.Finite.exists_le (fun z : Fin 116 × Fin 116 => cornerWeight z.1 z.2)
  obtain ⟨W, hW⟩ := _root_.Finite.exists_le (fun z : Fin 116 × Fin 16 => wallWeight z.1 z.2)
  have hbase (i j x y : ℕ) : baseWeight i j x y ≤ max (max C W) scale := by
    unfold baseWeight
    split_ifs with hi hj hj
    · exact (hC (⟨i, hi⟩, ⟨j, hj⟩)).trans ((le_max_left ..).trans (le_max_left ..))
    · exact (hW (⟨i, hi⟩, _)).trans ((le_max_right ..).trans (le_max_left ..))
    · exact (hW (⟨j, hj⟩, _)).trans ((le_max_right ..).trans (le_max_left ..))
    · exact le_max_right ..
  exact ⟨_, fun l r b t => Nat.add_le_add (hbase _ _ _ _)
    (Nat.mul_le_mul_left supplementWeight
      (Nat.mul_le_mul (supplementCount_le_two l r) (supplementCount_le_two b t)))⟩

/-- The finite, absolutely continuous measure used for coverage and wall shifts. -/
def density (a b : ℝ) : Density where
  μ := volume.withDensity (value a b)
  ac := withDensity_absolutelyContinuous _ _
  finite := by
    obtain ⟨M, hM⟩ := cellWeight_bounded
    have board : MeasurableSet (rect a b) := measurableSet_Icc.prod measurableSet_Icc
    rw [value, withDensity_indicator board,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => ENNReal.ofReal ((M : ℝ) / scale))
      fun p => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hM _ _ _ _)) (Nat.cast_nonneg _)))
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

private theorem one_le_value {a b : ℝ} {p : Point}
    (hp : p ∈ Icc fineProfile.depth (a - fineProfile.depth) ×ˢ
      Icc fineProfile.depth (b - fineProfile.depth)) : 1 ≤ value a b p := by
  obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hp
  change 29 / 4 ≤ p.1 at hl
  change p.1 ≤ a - 29 / 4 at hr
  change 29 / 4 ≤ p.2 at hb
  change p.2 ≤ b - 29 / 4 at ht
  have hrect : p ∈ rect a b := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have depth {x : ℝ} (h : 29 / 4 ≤ x) : 116 ≤ ⌊16 * x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hx := le_min (depth hl) (depth (x := a - p.1) (by linarith))
  have hy := le_min (depth hb) (depth (x := b - p.2) (by linarith))
  rw [value, indicator_of_mem hrect]
  simp only [cellWeight, baseWeight, dite_eq_right hx.not_gt, dite_eq_right hy.not_gt, Nat.cast_add]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (show (0 : ℝ) < scale by norm_num [scale]), one_mul]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- The central region has at least unit density, including where supplements overlap. -/
theorem central (a b : ℝ) (A : Set Point)
    (hA : A ⊆ Icc fineProfile.depth (a - fineProfile.depth) ×ˢ
      Icc fineProfile.depth (b - fineProfile.depth)) :
    volume.real A ≤ (density a b).μ.real A := by
  let S := Icc fineProfile.depth (a - fineProfile.depth) ×ˢ
    Icc fineProfile.depth (b - fineProfile.depth)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hm : volume.restrict S ≤ (density a b).μ := by
    rw [← withDensity_indicator_one hS]
    apply withDensity_mono (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ S
    · simpa only [indicator_of_mem hp, Pi.one_apply] using one_le_value hp
    · rw [indicator_of_notMem hp]
      exact zero_le
  apply ENNReal.toReal_mono ((measure_mono (subset_univ A)).trans_lt
    (lt_top_iff_ne_top.mpr (density a b).finite)).ne
  rw [← Measure.restrict_eq_self volume (show A ⊆ S from hA)]
  exact hm A

end SquarePacking.Finite.FineGrid
