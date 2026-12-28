module

public import SquarePacking.WastedSpace.SharpWaste.Charging.LongCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint charge for finite families of actual gaps

There is one list for used slab contacts and one for the
remaining long contacts. Each list is a set of ordered pairs
with their normals. Both lists may contain both directions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Family {ι : Type*} (tile : ι → UnitSquare) (η : ℝ) where
  keys : Finset (Contact ι)
  mid : Contact ι → ℝ
  width : Contact ι → ℝ
  valid : ∀ k ∈ keys, k.Valid tile η (mid k) (width k)

variable {ι α : Type*} {tile : ι → UnitSquare} {η : ℝ}

namespace Family

def total (D : Family tile η) := ∑ k ∈ D.keys, k.area tile (D.mid k) (D.width k)
def jumps (D : Family tile η) (δ : ℝ) := ∑ k ∈ D.keys, k.jump tile δ
def holes (D : Family tile η) := ⋃ k ∈ D.keys, k.gap tile (D.mid k) (D.width k)

theorem measurable (D : Family tile η) : MeasurableSet D.holes :=
  D.keys.measurableSet_biUnion fun k _ => k.measurable_gap ..

theorem volume_eq (D : Family tile η)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    D.holes ⊆ (⋃ k, (tile k).closedTile)ᶜ ∧ volume D.holes = ENNReal.ofReal D.total :=
  gap_family hd D.keys id D.mid D.width D.valid (Set.injOn_id _)

theorem nonneg (D : Family tile η) (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) : 0 ≤ D.total :=
  Finset.sum_nonneg (fun k h => (D.valid k h).nonneg hd)

theorem long_charge (D : Family tile η) (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (δ : ℝ) {u : ℝ} (pu : 0 ≤ u)
    (long : ∀ k ∈ D.keys, u ≤ D.width k) : u ^ 2 * D.jumps δ ≤ 2 * D.total := by
  rw [total, jumps, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pu (long k hk) 2)
    (abs_nonneg _)).trans ((D.valid k hk).jump_le hd δ)

theorem area_bound (W : Windows α) (D E : Family tile η)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (slabs : ∀ k ∈ D.keys, ∃ i t, SlabUse W tile k i t)
    (smooth : ∀ k ∈ E.keys, SmoothUse W tile k) :
    ENNReal.ofReal (D.total + E.total) ≤ volume (⋃ k, (tile k).closedTile)ᶜ := by
  have dis : Disjoint D.holes E.holes := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨k, hk, pk⟩ := mem_iUnion₂.mp hp
    obtain ⟨j, hj, pj⟩ := mem_iUnion₂.mp hq
    obtain ⟨i, t, use⟩ := slabs k hk
    exact disjoint_left.mp (disjoint_charges hd (D.valid k hk) (E.valid j hj)
      use (smooth j hj)) pk pj
  obtain ⟨sub, vol⟩ := D.volume_eq hd
  obtain ⟨sub', vol'⟩ := E.volume_eq hd
  rw [ENNReal.ofReal_add (D.nonneg hd) (E.nonneg hd), ← vol, ← vol',
    ← measure_union dis E.measurable]
  exact measure_mono (union_subset sub sub')

end Family

/-- For u close to one the coefficient of the long-contact
jump sum tends to one. This estimate only accounts for the
contacts, before estimating the smoothed field. -/
theorem joint_charge {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (W : Windows α) (D E : Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ E.keys, SmoothUse W P.pinwheelCompletion k)
    (δ : ℝ) {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ E.keys, u ≤ E.width k) :
    2 * D.total + u ^ 2 * E.jumps δ ≤ 2 * P.waste := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have h := Family.area_bound W D E hd slabs smooth
  rw [P.volume_pinwheelCompletion_uncovered hl,
    ENNReal.ofReal_le_ofReal_iff (P.waste_nonneg hl hl)] at h
  linarith only [h, E.long_charge hd δ pu long]

end SquarePacking.WastedSpace.SharpWaste.Charging
