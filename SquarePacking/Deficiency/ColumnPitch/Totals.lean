module

public import SquarePacking.Deficiency.ColumnPitch.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing on the disjoint central halves of the columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover WastedSpace.SharpWaste

variable {n k : ℕ} {P : Packing (Fin n) k k} {l u : ℝ}

def half (j : ℕ) := middle (j + 1 / 2 : ℝ)

theorem half_width (j : ℕ) : volume.real (half j) = 1 / 2 := by
  rw [half, middle, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem half_subset {j : ℕ} (hj : j < k) : half j ⊆ Icc (0 : ℝ) k := by
  have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  apply Icc_subset_Icc
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  linarith

theorem halves_disjoint (k : ℕ) : (Finset.range k : Set ℕ).PairwiseDisjoint half := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  rintro x ⟨a, b⟩ ⟨c, d⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    linarith
  have : (j : ℝ) + 1 ≤ i := by exact_mod_cast lt
  linarith

theorem half_sum {f : ℝ → ℝ} (fi : IntegrableOn f (Icc (0 : ℝ) k)) (nn : ∀ x, 0 ≤ f x) :
    (∑ j ∈ Finset.range k, ∫ x in half j, f x) ≤ ∫ x in Icc (0 : ℝ) k, f x := by
  have sub (j) (hj : j ∈ Finset.range k) := half_subset (Finset.mem_range.mp hj)
  rw [← integral_biUnion_finset _ (s := half) (fun _ _ => measurableSet_Icc)
    (halves_disjoint k) (fun j hj => fi.mono_set (sub j hj))]
  exact setIntegral_mono_set fi (ae_of_all _ nn) (Filter.Eventually.of_forall
    (iUnion₂_subset sub))

theorem area_sum (P : Packing (Fin n) k k) (l u : ℝ) :
    (∑ j ∈ Finset.range k, area P (j + 1 / 2) l u) ≤ holeArea P (Icc l u) := by
  let U := fun j => P.uncovered ∩ (half j ×ˢ Icc l u)
  have fin : volume P.uncovered ≠ ∞ := by
    rw [P.volume_uncovered (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have meas : MeasurableSet P.uncovered := (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isClosed_closedTile.measurableSet)
  have dis : (Finset.range k : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (halves_disjoint k hi hj ne) hx.2.1 hy.2.1
  have sub : (⋃ j ∈ Finset.range k, U j) ⊆ P.uncovered ∩ Prod.snd ⁻¹' Icc l u :=
    iUnion₂_subset fun _ _ _ h => ⟨h.1, h.2.2⟩
  have bound := measureReal_mono sub (measure_ne_top_of_subset inter_subset_left fin)
  rw [measureReal_biUnion_finset dis
    (fun _ _ => meas.inter (measurableSet_Icc.prod measurableSet_Icc))
    (fun _ _ => measure_ne_top_of_subset inter_subset_left fin)] at bound
  exact bound

def density (P : Packing (Fin n) k k) (l u : ℝ) :=
  ∫ z in Icc (0 : ℝ) k ×ˢ buffer l u, windowDensity P.pinwheelCompletion z

def load (P : Packing (Fin n) k k) (l u : ℝ) (j : ℕ) :=
  ∫ x in half j, lineCost P l u x

theorem load_nn (P : Packing (Fin n) k k) (l u : ℝ) (j : ℕ) :
    0 ≤ load P l u j := integral_nonneg (lineCost_nn P l u)

theorem density_eq (P : Packing (Fin n) k k) (l u : ℝ) :
    IntegrableOn (lineCost P l u) (Icc (0 : ℝ) k) ∧
      (∫ x in Icc (0 : ℝ) k, lineCost P l u x) = density P l u := by
  have prod : (volume : Measure Point).restrict (Icc (0 : ℝ) k ×ˢ buffer l u) =
      (volume.restrict (Icc (0 : ℝ) k)).prod (volume.restrict (buffer l u)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have h := (window_density_mass P (Nat.cast_nonneg _)).1.integrableOn
    (s := Icc (0 : ℝ) k ×ˢ buffer l u)
  rw [IntegrableOn, prod] at h
  refine ⟨h.integral_prod_left, ?_⟩
  rw [density, prod, integral_prod _ h]
  rfl

theorem load_sum (P : Packing (Fin n) k k) (l u : ℝ) :
    (∑ j ∈ Finset.range k, load P l u j) ≤ density P l u :=
  (half_sum (density_eq P l u).1 (lineCost_nn P l u)).trans_eq (density_eq P l u).2

end SquarePacking.Deficiency.ColumnPitch
