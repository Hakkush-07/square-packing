module

public import SquarePacking.WastedSpace.SharpWaste.Charging.PackingPersistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nearby seed heights share a tile

Take a lower-row center from the first run, then find a
lower-row neighbor at its coordinate in the second. Only the
second search incurs the horizontal rounding error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {i j : ι} {u z t ρ σ B : ℝ}

def LowerRow (X Y θ : ι → ℝ) (u z t B : ℝ) :=
  ∀ x ∈ Icc u z, NearRow X Y θ x (t - 1 / 2) B

theorem Persistence.lower (R : Persistence X Y θ i j u z t ρ σ B)
    (sign : |σ| = 1) (nn : ∀ k, 0 ≤ θ k) : LowerRow X Y θ (u + 2) (z - 2) t B := by
  intro x hx
  obtain ⟨a, b⟩ := R.cover nn hx
  rcases eq_or_eq_neg_of_abs_eq sign with rfl | rfl
  · exact a
  rwa [neg_div, ← sub_eq_add_neg] at b

theorem shared_tile {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {d : TransportDirection} {u' z' t' x : ℝ}
    (first : LowerRow (transverse tile d 1) (level tile d)
      (fun k => (tile k).inclination) u z t B)
    (second : LowerRow (transverse tile d 1) (level tile d)
      (fun k => (tile k).inclination) u' z' t' B)
    (common : x ∈ Icc u z) (room : x ∈ Icc (u' + 1) (z' - 1))
    (small : B ≤ 1 / 20) (near : |t - t'| < 1 / 3) :
    |t - t'| ≤ 2 * B := by
  obtain ⟨i, xi, yi, hi⟩ := first x common
  obtain ⟨j, xj, yj, hj⟩ := second (transverse tile d 1 i)
    ⟨by linarith [room.1, abs_le.mp xi], by linarith [room.2, abs_le.mp xi]⟩
  have eq : i = j := by
    by_contra ne
    have far : 1 - 2 * B ≤ dist (tile j).center (tile i).center := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff]
      exact tile_separation hi hj (hd ne)
    rw [← d.physical.symm.dist_map, Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at far
    simp only [transverse, one_mul] at xj
    unfold level at yi yj
    exact far.elim (fun w => by linarith) (fun w => w.not_gt
      (abs_lt.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj, abs_lt.mp near])))
  subst j
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj])

end SquarePacking.WastedSpace.SharpWaste.Charging
