module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Tactic.FieldSimp

/-! # Dilation of centres

Expanding just the centres gives disjoint closed tiles from a packing.
The inverse map also turns a closed piercing set into an interior one.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking

namespace UnitCube

variable {d : ℕ} {s x : ℝ} (q : UnitCube d)

/-- Move the centre by a factor of `s`, keeping the side length and orientation. -/
def scaleCenter (s : ℝ) : UnitCube d := {q with center := s • q.center}

theorem pull_scaleCenter (hs : 1 < s) {p : Point d} (hp : p ∈ (q.scaleCenter s).closedTile) :
    s⁻¹ • p ∈ q.openTile := by
  have hpos : 0 < s := zero_lt_one.trans hs
  have hcoord : q.coord (s⁻¹ • p) = s⁻¹ • (q.scaleCenter s).coord p := by
    change q.frame (s⁻¹ • p - q.center) = s⁻¹ • q.frame (p - s • q.center)
    rw [← map_smul, smul_sub, inv_smul_smul₀ hpos.ne']
  apply mem_openTile.mpr
  intro j
  rw [hcoord, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc
    _ ≤ s⁻¹ * (1 / 2) := by gcongr; exact mem_closedTile.mp hp j
    _ < 1 / 2 := by nlinarith [inv_lt_one_of_one_lt₀ hs]

theorem scaleCenter_contained (hs : 1 < s) (hq : q.closedTile ⊆ container d x) :
    (q.scaleCenter s).closedTile ⊆ container d (s * x) := by
  intro p hp
  have hpos : 0 < s := zero_lt_one.trans hs
  have h := hq (q.openTile_subset_closedTile (q.pull_scaleCenter hs hp))
  have he (j : Fin d) : s * (s⁻¹ * p j) = p j := by field_simp
  constructor
  · intro j
    rw [← he j]
    exact mul_nonneg hpos.le (h.1 j)
  · intro j
    rw [← he j]
    exact mul_le_mul_of_nonneg_left (h.2 j) hpos.le

end UnitCube

/-- A scale factor that leaves room below the larger side, even when x is zero. -/
theorem exists_center_scale {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ s : ℝ, 1 < s ∧ s * x < y := by
  have hden : 0 < x + 1 := by linarith
  have hs : 1 < (y + 1) / (x + 1) := (one_lt_div hden).mpr (by linarith)
  exact ⟨_, hs, by linarith [div_mul_cancel₀ (y + 1) hden.ne']⟩

/-- Expanding the centres of a packing strictly below a target side makes
the closed cubes disjoint and still leaves room below the target. -/
theorem Packing.exists_closed_disjoint {d : ℕ} {ι : Type*} {x y : ℝ} (P : Packing d ι x)
    (hx : 0 ≤ x) (hxy : x < y) :
    ∃ x' : ℝ, 0 ≤ x' ∧ x' < y ∧ ∃ P' : Packing d ι x',
      Pairwise fun i j => Disjoint (P'.tile i).closedTile (P'.tile j).closedTile := by
  obtain ⟨s, hs, hlt⟩ := exists_center_scale hx hxy
  let tile i := (P.tile i).scaleCenter s
  have hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (P.disjoint hij)
      ((P.tile i).pull_scaleCenter hs hi) ((P.tile j).pull_scaleCenter hs hj)
  refine ⟨s * x, mul_nonneg (zero_le_one.trans hs.le) hx, hlt, ⟨tile, ?_, ?_⟩, hd⟩
  · exact fun i => (P.tile i).scaleCenter_contained hs (P.contained i)
  · intro i j hij
    exact (hd hij).mono (tile i).openTile_subset_closedTile (tile j).openTile_subset_closedTile

end SquarePacking.HypercubePacking
