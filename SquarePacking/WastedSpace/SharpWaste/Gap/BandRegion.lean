module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.Regions
import Mathlib.Tactic.Linarith

/-! # The part of a band far from the high tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {ι : Type} {tile : ι → UnitSquare} {x δ a t : ℝ} {j : Bool}

/-- A Euclidean neighborhood of radius O(x²), independent of the sampling
distance. This covers the reserve and its one-unit zero test. -/
def bandRadius (x : ℝ) := 2 * (6 * x ^ 2 + 10) + 1

def nearHigh (tile : ι → UnitSquare) (a x : ℝ) (j : Bool) :=
  {z | ∃ i, (tile i).inclination = a ∧
    (disk ((axis j).physical z) (bandRadius x) ∩ (tile i).closedTile).Nonempty}

theorem nearHigh_open : IsOpen (nearHigh tile a x j) := by
  have eq : nearHigh tile a x j =
      ⋃ i, ⋃ _ : (tile i).inclination = a, ⋃ u ∈ (tile i).closedTile,
        (axis j).physical ⁻¹' disk u (bandRadius x) := by
    ext z
    simp only [nearHigh,mem_ofPred_eq,mem_iUnion,mem_preimage,Set.Nonempty,mem_inter_iff]
    exact ⟨fun ⟨i,hi,u,hu,h⟩ => ⟨i,hi,u,h,mem_disk_comm.mp hu⟩,
      fun ⟨i,hi,u,h,hu⟩ => ⟨i,hi,u,mem_disk_comm.mp hu,h⟩⟩
  rw [eq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion
    fun _ => (isOpen_disk ..).preimage (axis j).physical.continuous

theorem low_margin {Y : Set Point} (single : SingleHigh tile δ t a)
    (away : ∀ y ∈ Y, y ∉ nearHigh tile a x j) {z : Point}
    (near : z ∈ Metric.thickening 1 (testMargin x j Y)) :
    lowNear tile t (3 * x ^ 2 + 2) z := by
  obtain ⟨v,hv,dv⟩ := Metric.mem_thickening_iff.mp near
  obtain ⟨y,hy,dy⟩ := near_test hv
  intro i u hu du
  apply (single.2.2 i).resolve_right
  intro eq
  apply away y hy
  refine ⟨i,eq,u,?_,(tile i).openTile_subset_closedTile hu⟩
  have h : dist u ((axis j).physical y) ≤ 6 * x ^ 2 + 10 := by
    rw [dist_comm] at du
    exact (dist_triangle u v _).trans (by linarith only [dist_triangle u z v,du,dv,dy])
  let e := Complex.equivRealProdCLM.symm
  change dist (e u) (e ((axis j).physical y)) < _
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  generalize (axis j).physical y = p at h ⊢
  change |u.1 - p.1| + |u.2 - p.2| < _
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  unfold bandRadius
  linarith only [h.1,h.2]

end SquarePacking.WastedSpace.SharpWaste.Gap
