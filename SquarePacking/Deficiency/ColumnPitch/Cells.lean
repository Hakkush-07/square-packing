module

public import SquarePacking.Deficiency.ColumnPitch.Horizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the horizontal phase estimates on sections to the column sums -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

variable {n k j : ℕ} {P : Packing (Fin n) k k} {l u B : ℝ}

def SectionBound (P : Packing (Fin n) k k) (l u B : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) (k + 1)),
    (∫ y in buffer l u, defect P (x, y)) ≤ B

theorem column_sum (P : Packing (Fin n) k k) (l u : ℝ) (j : ℕ) :
    (∑ i ∈ group P l u (index P) j, (|(P.tile i).center.1 - (j + 1 / 2 : ℝ)| +
      (P.tile i).inclination)) ≤ ∫ p in zone l u j, defect P p := by
  let S := group P l u (index P) j
  have ig : IntegrableOn (defect P) (zone l u j) :=
    defect_integrable P (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have sub : (⋃ i ∈ S, (P.tile i).openTile) ⊆ zone l u j :=
    iUnion₂_subset fun _ h => zone_contains h
  apply le_trans _ (setIntegral_mono_set ig (ae_of_all _ (defect_nn P))
    (Filter.Eventually.of_forall sub))
  rw [integral_biUnion_finset S (fun i _ => (P.tile i).isOpen_openTile.measurableSet)
    (fun _ _ _ _ h => P.disjoint h) (fun _ h => ig.mono_set (zone_contains h))]
  refine Finset.sum_le_sum fun i hi => ?_
  have bound := setIntegral_mono_on (integrableOn_const (by simp))
    (ig.mono_set (zone_contains hi)) (P.tile i).isOpen_openTile.measurableSet
    (fun _ hp => tile_defect hp)
  have eq := (Finset.mem_filter.mp hi).2.2
  simpa [setIntegral_const, measureReal_def, eq] using bound

theorem SectionBound.area (sections : SectionBound P l u B) (hj : j < k) :
    (∫ p in zone l u j, defect P p) ≤ 3 * B := by
  let I := Icc ((j : ℝ) - 1) (j + 2 : ℝ)
  have sub : I ⊆ Icc (-1 : ℝ) (k + 1) := by
    have b : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    exact Icc_subset_Icc (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
  have prod : (volume : Measure Point).restrict (zone l u j) =
      (volume.restrict I).prod (volume.restrict (buffer l u)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rfl
  have ig : IntegrableOn (defect P) (zone l u j) :=
    defect_integrable P (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  rw [IntegrableOn, prod] at ig
  rw [prod, integral_prod _ ig]
  have fin : volume I ≠ ∞ := measure_Icc_lt_top.ne
  have le := integral_mono_ae ig.integral_prod_left (integrableOn_const (C := B) fin)
    (ae_mono (Measure.restrict_mono_set _ sub) sections)
  have size : volume.real I = 3 := by
    unfold I
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [setIntegral_const, size, smul_eq_mul] at le
  exact le

/-- No prior alignment, tilt bound or row selection is needed. -/
theorem SectionBound.aligned (sections : SectionBound P l u B) (bottom : 0 ≤ l)
    (top : u ≤ k) (nn : 0 ≤ B) (small : 3 * B ≤ 1 / 16) :
    Aligned P l u (3 * B) (index P) where
  bottom := bottom
  top := top
  index := fun i _ => index_lt P i
  nn := by positivity
  small := small
  sum := fun j hj => (column_sum P l u j).trans (sections.area hj)

end SquarePacking.Deficiency.ColumnPitch
