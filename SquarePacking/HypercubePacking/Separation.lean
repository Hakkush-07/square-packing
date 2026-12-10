module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Tactic.FieldSimp

/-! # Separating the closed hypercubes in a strict packing -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking

/-- Expanding the locations of the centres, while keeping the unit side length, makes
the closed cubes disjoint. Each point of the resulting closed cube pulls back into
the original open cube under inverse dilation. -/
theorem Packing.exists_closed_disjoint {d : ℕ} {ι : Type*} {x y : ℝ} (P : Packing d ι x)
    (hx : 0 ≤ x) (hxy : x < y) :
    ∃ x' : ℝ, 0 ≤ x' ∧ x' < y ∧ ∃ P' : Packing d ι x',
      Pairwise fun i j => Disjoint (P'.tile i).closedTile (P'.tile j).closedTile := by
  let s := (y + 1) / (x + 1)
  have hden : 0 < x + 1 := by linarith
  have hs : 1 < s := (one_lt_div hden).mpr (by linarith)
  have hpos : 0 < s := by linarith
  have hscale : s * (x + 1) = y + 1 := div_mul_cancel₀ _ hden.ne'
  let tile (i : ι) : UnitCube d := {P.tile i with center := s • (P.tile i).center}
  have pull {i : ι} {p : Point d} (hp : p ∈ (tile i).closedTile) :
      s⁻¹ • p ∈ (P.tile i).openTile := by
    have hcoord : (P.tile i).coord (s⁻¹ • p) = s⁻¹ • (tile i).coord p := by
      unfold UnitCube.coord
      change (P.tile i).frame (s⁻¹ • p - (P.tile i).center) =
        s⁻¹ • (P.tile i).frame (p - s • (P.tile i).center)
      rw [← map_smul, smul_sub, inv_smul_smul₀ hpos.ne']
    apply UnitCube.mem_openTile.mpr
    intro j
    rw [hcoord, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc
      _ ≤ s⁻¹ * (1 / 2) := by gcongr; exact UnitCube.mem_closedTile.mp hp j
      _ < 1 / 2 := by nlinarith [inv_lt_one_of_one_lt₀ hs]
  have hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (P.disjoint hij) (pull hi) (pull hj)
  refine ⟨s * x, mul_nonneg hpos.le hx, by linarith, ⟨tile, ?_, ?_⟩, hd⟩
  · intro i p hp
    have h := P.contained i ((P.tile i).openTile_subset_closedTile (pull hp))
    have he (j : Fin d) : s * (s⁻¹ * p j) = p j := by field_simp
    constructor
    · intro j
      rw [← he j]
      exact mul_nonneg hpos.le (h.1 j)
    · intro j
      rw [← he j]
      exact mul_le_mul_of_nonneg_left (h.2 j) hpos.le
  · intro i j hij
    exact (hd hij).mono (tile i).openTile_subset_closedTile (tile j).openTile_subset_closedTile

end SquarePacking.HypercubePacking
