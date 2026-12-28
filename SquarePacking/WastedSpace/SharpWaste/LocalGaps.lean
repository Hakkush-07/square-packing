module

public import SquarePacking.WastedSpace.SharpWaste.TileSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaps and finite selections in a buffered square

Every hole of the inner square contributes to the radius-ten waste
on at least the unit disk about it. A second unit of buffer suffices
to include all the tiles meeting the inner square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

theorem gaps_ae (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    gaps tile =ᵐ[volume] (⋃ i, (tile i).closedTile)ᶜ := by
  let : Countable ι := countable_tiles tile hd
  have eq : ∀ᵐ p ∂volume, ∀ i, p ∈ (tile i).closedTile ↔ p ∈ (tile i).openTile :=
    ae_all_iff.mpr fun i => (tile i).closedTile_ae_eq_openTile
  filter_upwards [eq] with p hp
  simp only [gaps, mem_compl_iff, mem_iUnion, hp]

/-- A unit buffer turns the local waste integral into an area bound in the inner square. -/
theorem gap_area_le (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (z : Point) {r R : ℝ} (h : r + 1 ≤ R) :
    volume.real (box z r ∩ gaps tile) ≤ boxWaste tile z R := by
  let U := (⋃ i, (tile i).closedTile)ᶜ
  let D := box z r ∩ U
  have cmp (p : Point) :
      localWaste D 1 p ≤ (box z R).indicator (localWaste U 10) p := by
    by_cases hp : p ∈ box z R
    · rw [indicator_of_mem hp]
      exact measure_mono (inter_subset_inter (disk_mono p (by norm_num)) inter_subset_right)
    rw [indicator_of_notMem hp, localWaste]
    have empty : disk p 1 ∩ D = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx, hxr, _⟩
      obtain ⟨a, b⟩ := mem_box_iff.mp (disk_subset_box _ _ (mem_disk_comm.mp hx))
      obtain ⟨c, d⟩ := mem_box_iff.mp hxr
      exact hp (mem_box_iff.mpr ⟨(abs_sub_le _ x.1 _).trans (by linarith),
        (abs_sub_le _ x.2 _).trans (by linarith)⟩)
    rw [empty, measure_empty]
  have major := lintegral_mono (μ := volume) cmp
  rw [lintegral_localWaste, lintegral_indicator (measurableSet_box z R)] at major
  have unit : 1 ≤ diskArea 1 := by
    let q : UnitSquare := ⟨0, 0⟩
    exact q.volume_closedTile.symm.trans_le
      ((measure_mono q.closedTile_subset_disk).trans_eq (volume_disk q.center 1))
  have cost : (∫⁻ p in box z R, localWaste U 10 p) = ENNReal.ofReal (boxWaste tile z R) := by
    rw [boxWaste, ofReal_integral_eq_lintegral_ofReal (integrableOn_wasteAt tile z R)
      (ae_of_all _ (wasteAt_nonneg tile))]
    exact lintegral_congr fun p => (ENNReal.ofReal_toReal (localWaste_ne_top U 10 p)).symm
  rw [cost] at major
  rw [measureReal_def, measure_congr (Filter.EventuallyEqSet.rfl.inter (gaps_ae hd))]
  have le : volume D ≤ ENNReal.ofReal (boxWaste tile z R) :=
    (le_mul_of_one_le_left (show 0 ≤ volume D from bot_le) unit).trans major
  simpa only [ENNReal.toReal_ofReal (boxWaste_nonneg tile z R)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top le

/-- Select exactly the tiles meeting a compact inner square. -/
theorem exists_box_tiles (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (z : Point) (r : ℝ) :
    ∃ s : Finset ι, ∀ i, i ∈ s ↔ (box z r ∩ (tile i).closedTile).Nonempty := by
  classical
  let ρ := fun p => ‖Complex.equivRealProdCLM.symm p‖
  obtain ⟨R, hR⟩ := ((compact_box z r).image
    (show Continuous ρ from Complex.equivRealProdCLM.symm.continuous.norm)).bddAbove
  obtain ⟨T, _, hT, _⟩ := exists_finset_disk_cover tile hd 0 (R + 1)
  refine ⟨T.filter fun i => (box z r ∩ (tile i).closedTile).Nonempty, fun i => ?_⟩
  rw [Finset.mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨p, hp, hi⟩
  have hball : p ∈ disk 0 (R + 1) := by
    change dist (Complex.equivRealProdCLM.symm p) 0 < _
    rw [dist_zero_right]
    exact (hR (mem_image_of_mem ρ hp)).trans_lt (lt_add_one R)
  exact (hT i).mpr (mem_disk_comm.mp
    ((tile i).disk_subset_center_disk hi (R + 1) (mem_disk_comm.mp hball)))

end SquarePacking.WastedSpace.SharpWaste
