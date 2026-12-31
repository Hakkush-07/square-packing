module

public import SquarePacking.SquareCovering.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Overlap, overhang and the area charged to each tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- Give each point of the target to the first tile containing it.
The tie-breaking rule applies on closed edges as well. -/
def owned (t : Fin n → UnitSquare) (L : ℝ) : Fin n → Set Point :=
  disjointed fun i => rect L L ∩ (t i).closedTile

/-- The remainder counts both overhang and overlap with earlier tiles. -/
def remainder (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) :=
  (t i).closedTile \ owned t L i

def exceptional (t : Fin n → UnitSquare) (L : ℝ) := ⋃ i, remainder t L i

/-- Count each index separately, even when two tiles coincide. -/
def excessDensity (t : Fin n → UnitSquare) (L : ℝ) (p : Point) : ℝ :=
  (∑ i, (t i).closedTile.indicator 1 p) - (rect L L).indicator 1 p

theorem owned_subset (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) :
    owned t L i ⊆ rect L L ∩ (t i).closedTile :=
  disjointed_subset (fun j => rect L L ∩ (t j).closedTile) i

theorem owned_disjoint (t : Fin n → UnitSquare) (L : ℝ) :
    Pairwise fun i j => Disjoint (owned t L i) (owned t L j) :=
  disjoint_disjointed _

theorem measurable_owned (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) :
    MeasurableSet (owned t L i) := by
  have m (i : Fin n) : MeasurableSet (rect L L ∩ (t i).closedTile) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter (t i).isClosed_closedTile.measurableSet
  rw [owned, disjointed_eq_inter_compl]
  exact (m _).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (m j).compl)

theorem measurable_remainder (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) :
    MeasurableSet (remainder t L i) :=
  (t i).isClosed_closedTile.measurableSet.diff (measurable_owned t L i)

theorem measurable_exceptional (t : Fin n → UnitSquare) (L : ℝ) :
    MeasurableSet (exceptional t L) := MeasurableSet.iUnion (measurable_remainder t L)

namespace Covers

variable (c : Covers t (rect L L))
include c

theorem union_owned : (⋃ i, owned t L i) = rect L L := by
  rw [owned, iUnion_disjointed]
  exact subset_antisymm (iUnion_subset fun _ => inter_subset_left) fun p hp => by
    obtain ⟨i, hi⟩ := c p hp
    exact mem_iUnion.mpr ⟨i, hp, hi⟩

theorem sum_owned (f : Point → ℝ) (p : Point) :
    ∑ i, (owned t L i).indicator f p = (rect L L).indicator f p := by
  by_cases hp : p ∈ rect L L
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ hp : p ∈ ⋃ i, owned t L i)
    rw [Finset.sum_eq_single i, indicator_of_mem hi, indicator_of_mem hp]
    · exact fun j _ ne => indicator_of_notMem
        (fun hj => disjoint_left.mp (owned_disjoint t L ne) hj hi) _
    · simp
  · rw [indicator_of_notMem hp]
    exact Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun h => hp ((owned_subset t L i h).1)) _

theorem integral_owned {f : Point → ℝ} (hf : ∀ i, IntegrableOn f (owned t L i)) :
    ∑ i, ∫ p in owned t L i, f p = ∫ p in rect L L, f p := by
  have hi (i : Fin n) : Integrable ((owned t L i).indicator f) :=
    (integrable_indicator_iff (measurable_owned t L i)).mpr (hf i)
  have m : MeasurableSet (rect L L) := measurableSet_Icc.prod measurableSet_Icc
  rw [← integral_indicator m, ← funext (c.sum_owned f), integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (integral_indicator (measurable_owned t L i)).symm

theorem density_eq (p : Point) :
    excessDensity t L p = ∑ i, (remainder t L i).indicator (1 : Point → ℝ) p := by
  unfold excessDensity
  rw [← c.sum_owned, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [remainder, indicator_sdiff ((owned_subset t L i).trans inter_subset_right)]
  rfl

theorem density_nonneg (p : Point) : 0 ≤ excessDensity t L p := by
  rw [c.density_eq]
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) p

theorem integral_density (hL : 0 ≤ L) :
    Integrable (excessDensity t L) ∧ (∫ p, excessDensity t L p) = n - L ^ 2 ∧
    (∑ i, volume.real (remainder t L i)) = n - L ^ 2 := by
  have hi (i : Fin n) : Integrable ((remainder t L i).indicator (1 : Point → ℝ)) :=
    (integrable_indicator_iff (measurable_remainder t L i)).mpr
      (integrableOn_const (ne_top_of_le_ne_top (by simp)
        (measure_mono (show remainder t L i ⊆ (t i).closedTile from sdiff_subset))))
  rw [funext c.density_eq]
  have total : (∑ i, volume.real (remainder t L i)) = n - L ^ 2 := by
    have eq (i : Fin n) : volume.real (remainder t L i) = 1 - volume.real (owned t L i) := by
      rw [remainder, measureReal_sdiff ((owned_subset t L i).trans inter_subset_right)
        (measurable_owned t L i) (by simp)]
      simp [measureReal_def]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← measureReal_iUnion_fintype (owned_disjoint t L)
      (measurable_owned t L) (fun i => ne_top_of_le_ne_top (by simp)
        (measure_mono ((owned_subset t L i).trans inter_subset_right))), c.union_owned]
    simp [measureReal_def, Packing.volume_rect hL, ENNReal.toReal_ofReal (mul_nonneg hL hL), sq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_, total⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simpa only [integral_indicator_one (measurable_remainder t L _)] using total

theorem exceptional_le (hL : 0 ≤ L) :
    volume (exceptional t L) ≤ ENNReal.ofReal (n - L ^ 2) := by
  have bound := measure_iUnion_le (μ := volume) (remainder t L)
  rw [tsum_fintype] at bound
  have finite (i : Fin n) : volume (remainder t L i) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (show remainder t L i ⊆ (t i).closedTile
      from sdiff_subset))
  rw [← (c.integral_density hL).2.2, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => measureReal_nonneg)]
  simpa only [exceptional, measureReal_def, ENNReal.ofReal_toReal (finite _)] using bound

end Covers

end SquarePacking.SquareCovering
