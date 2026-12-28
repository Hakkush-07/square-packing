module

public import SquarePacking.WastedSpace.Transition.Transverse
public import SquarePacking.WastedSpace.SharpWaste.Gap.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reserving slit holes in the two families of contact payments -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Charging

variable {r η u : ℝ} {ι : Type} {tile : ι → UnitSquare}

/-- The only geometric exclusion needed here is for the parallel slits.
Perpendicular intersections are allowed and estimated explicitly. -/
def Transverse (r : ℝ) (A : Set Point) (F : Charging.Family tile η) :=
  ∀ K ∈ F.keys, ∀ p ∈ A, p ∈ K.gap tile (F.mid K) (F.width K) →
    Int.fract (K.normal.physical.symm p).1 < r

theorem overlap (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (pu : 0 < u)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (F : Charging.Family tile η) (width : ∀ K ∈ F.keys, u ≤ F.width K)
    {A : Set Point} (side : Transverse r A F) :
    volume.real (A ∩ F.holes) ≤ 4 * r / u * F.total := by
  unfold Charging.Family.holes Charging.Family.total
  simp only [inter_iUnion, Finset.mul_sum]
  apply (measureReal_biUnion_finset_le F.keys (fun k =>
    A ∩ k.gap tile (F.mid k) (F.width k))).trans
  exact Finset.sum_le_sum fun k hk => crossing hr hu pu (width k hk) hd
    (F.valid k hk) (side k hk)

/-- A transverse crossing of either family of contacts costs only a
relative error. The two terms use the *same* packing waste after the
reserve is subtracted. Neither family has to avoid every slit. -/
theorem joint {α : Type*} {n : ℕ} {L δ v : ℝ} {P : Packing (Fin n) L L}
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (pu : 0 < u) (uv : u ≤ v)
    (W : Windows α) (D G : Charging.Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (wide : ∀ k ∈ D.keys, u ≤ D.width k) (long : ∀ k ∈ G.keys, v ≤ G.width k)
    (A : Set Point) (ma : MeasurableSet A) (empty : A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    (sD : Transverse r A D) (sG : Transverse r A G) :
    2 * D.total + v ^ 2 * G.jumps δ ≤
      2 * (P.waste - volume.real A) + 8 * r / u * P.waste := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have area := Charging.Family.area_bound W D G hd slabs smooth
  rw [P.volume_pinwheelCompletion_uncovered hl,
    ENNReal.ofReal_le_ofReal_iff (P.waste_nonneg hl hl)] at area
  have both := D.measurable.union G.measurable
  have cap := Gap.joint_with_reserve hl W D G slabs smooth δ (pu.le.trans uv) long
    (A \ (D.holes ∪ G.holes)) (ma.diff both) (sdiff_subset.trans empty) disjoint_sdiff_left
  have fin : volume A ≠ ∞ := ne_top_of_le_ne_top
    ((P.volume_pinwheelCompletion_uncovered hl).trans_ne ENNReal.ofReal_ne_top) (measure_mono empty)
  have split := measureReal_inter_add_sdiff both fin
  have lost : volume.real (A ∩ (D.holes ∪ G.holes)) ≤ 4 * r / u * P.waste := by
    rw [inter_union_distrib_left]
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (overlap hr hu pu hd D wide sD)
      (overlap hr hu pu hd G (fun k h => uv.trans (long k h)) sG)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left area (by positivity)
  change 2 * D.total + v ^ 2 * G.jumps δ +
    2 * volume.real (A \ (D.holes ∪ G.holes)) ≤ 2 * P.waste at cap
  rw [show 8 * r / u = 2 * (4 * r / u) by ring]
  linarith only [lost, split, cap]

end SquarePacking.WastedSpace.Transition
