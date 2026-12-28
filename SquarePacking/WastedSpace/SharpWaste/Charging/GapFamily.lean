module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GapArea
public import SquarePacking.WastedSpace.SharpWaste.PhysicalPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One area account for both normal directions

Each pair of tiles is indexed in the order of its normal.
No disjointness hypothesis is placed on the physical gaps.
It follows from the contact margins and disjoint tile interiors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {η c w : ℝ}

namespace Contact

def low (K : Contact ι) (tile : ι → UnitSquare) := K.normal.sectionTile (tile K.lower)
def high (K : Contact ι) (tile : ι → UnitSquare) := K.normal.sectionTile (tile K.upper)

def gap (K : Contact ι) (tile : ι → UnitSquare) (c w : ℝ) :=
  K.normal.physical.symm ⁻¹' stripGap (K.low tile) (K.high tile) c w

def area (K : Contact ι) (tile : ι → UnitSquare) (c w : ℝ) :=
  w * thickness (K.low tile) (K.high tile) c

structure Valid (K : Contact ι) (tile : ι → UnitSquare) (η c w : ℝ) : Prop where
  distinct : K.lower ≠ K.upper
  segment : Segment (K.low tile) (K.high tile) η c w

theorem measurable_gap (K : Contact ι) (tile : ι → UnitSquare) (c w : ℝ) :
    MeasurableSet (K.gap tile c w) :=
  (stripGap_measurable ..).preimage K.normal.physical.symm.continuous.measurable

variable {K : Contact ι} (D : K.Valid tile η c w)
  (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
include D hd

theorem Valid.disjoint : Disjoint (K.low tile).openTile (K.high tile).openTile :=
  sections_disjoint hd K.normal D.distinct

theorem Valid.nonneg : 0 ≤ K.area tile c w :=
  mul_nonneg D.segment.length.le (D.segment.nonneg (D.disjoint hd))

theorem Valid.volume : volume (K.gap tile c w) = ENNReal.ofReal (K.area tile c w) := by
  have eq : ⇑K.normal.physical.symm = K.normal.physical := by cases K.normal <;> rfl
  rw [gap, eq, K.normal.volume_preimage_physical]
  exact D.segment.area (D.disjoint hd)

theorem Valid.hole {p : Point} (hp : p ∈ K.gap tile c w) :
    K.contains tile η p ∧ p ∈ (⋃ k, (tile k).closedTile)ᶜ := by
  let z := K.normal.physical.symm p
  obtain ⟨h, ha, hb⟩ := (D.segment.safe z.1 hp.1).gap hp.2.1 hp.2.2
  refine ⟨h, ?_⟩
  rintro covered
  obtain ⟨k, hk⟩ := mem_iUnion.mp covered
  have hz : z ∈ (K.normal.sectionTile (tile k)).closedTile := by
    simpa only [K.normal.closedTile_sectionTile, mem_preimage, z,
      LinearIsometryEquiv.apply_symm_apply] using hk
  by_cases lo : k = K.lower
  · subst k; exact ha hz
  by_cases hi : k = K.upper
  · subst k; exact hb hz
  exact h.no_third (sections_disjoint hd K.normal lo) (sections_disjoint hd K.normal hi) hz

end Contact

theorem gap_family {α : Type*} (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (S : Finset α)
    (K : α → Contact ι) (c w : α → ℝ)
    (valid : ∀ i ∈ S, (K i).Valid tile η (c i) (w i)) (once : Set.InjOn K S) :
    let V := ⋃ i ∈ S, (K i).gap tile (c i) (w i)
    V ⊆ (⋃ k, (tile k).closedTile)ᶜ ∧
      volume V = ENNReal.ofReal (∑ i ∈ S, (K i).area tile (c i) (w i)) := by
  intro V
  have pair : (S : Set α).PairwiseDisjoint (fun i => (K i).gap tile (c i) (w i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ p q =>
      ne (once hi hj (Contact.unique hd ((valid i hi).hole hd p).1 ((valid j hj).hole hd q).1))
  constructor
  · intro p hp
    obtain ⟨i, hi, inside⟩ := mem_iUnion₂.mp hp
    exact ((valid i hi).hole hd inside).2
  unfold V
  rw [measure_biUnion_finset pair (fun i _ => (K i).measurable_gap _ _ _),
    ENNReal.ofReal_sum_of_nonneg (fun i hi => (valid i hi).nonneg hd)]
  exact Finset.sum_congr rfl fun i hi => (valid i hi).volume hd

end SquarePacking.WastedSpace.SharpWaste.Charging
