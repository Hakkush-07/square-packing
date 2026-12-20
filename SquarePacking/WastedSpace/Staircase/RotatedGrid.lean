module

public import SquarePacking.WastedSpace.Staircase.Regions
public import SquarePacking.Geometry.ExteriorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A square filled from a grid at a prescribed angle

Retain the rotated grid cells contained in the square. They cover the
concentric square obtained by removing a border of width two.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Staircase

private theorem near_center (q : UnitSquare) (z : Point) (hz : z ∈ q.closedTile) :
    |z.1 - q.center.1| < 1 ∧ |z.2 - q.center.2| < 1 := by
  have h := q.closedTile_subset_disk hz
  change dist (Complex.measurableEquivRealProd.symm z)
    (Complex.measurableEquivRealProd.symm q.center) < 1 at h
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm] at h
  change (z.1 - q.center.1) * (z.1 - q.center.1) +
    (z.2 - q.center.2) * (z.2 - q.center.2) < 1 ^ 2 at h
  constructor <;> rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one, sq_abs] <;>
    nlinarith [sq_nonneg (z.1 - q.center.1), sq_nonneg (z.2 - q.center.2)]

/-- An arbitrary grid angle costs at most eight times the side length. -/
theorem rotated_grid (θ : ℝ) {B : ℝ} (hb : 4 ≤ B) :
    Fits {θ} (box B B) (B ^ 2 - 8 * B) := by
  classical
  let q : UnitSquare := ⟨(0,0),θ⟩
  let cell (i : ℤ × ℤ) : UnitSquare :=
    ⟨q.verticalLine (gridSquare i).center.1 (gridSquare i).center.2,θ⟩
  have coords (i : ℤ × ℤ) (z : Point) :
      (cell i).coord z = (gridSquare i).coord (q.coord z) := by
    ext <;> simp only [cell, UnitSquare.coord, UnitSquare.verticalLine, gridSquare, q,
      Real.sin_zero, Real.cos_zero]
    · linear_combination -((i.1 : ℝ) + 1/2) * Real.sin_sq_add_cos_sq θ
    · linear_combination -((i.2 : ℝ) + 1/2) * Real.sin_sq_add_cos_sq θ
  let ι := {i : ℤ × ℤ // (cell i).closedTile ⊆ rect B B}
  have pack {α : Type} (e : α → ι) (inj : Function.Injective e) :
      Pairwise fun i j => Disjoint (cell (e i).val).openTile (cell (e j).val).openTile := by
    intro i j hij
    rw [disjoint_left]
    intro z hi hj
    simp only [UnitSquare.openTile, mem_preimage, coords] at hi hj
    exact disjoint_left.mp (gridSquare_disjoint ((Subtype.val_injective.comp inj).ne hij)) hi hj
  have bp : 0 ≤ B := by linarith
  have : Finite ι := by
    by_contra h
    let : Infinite ι := ⟨h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (B * B)
    let e : Fin n ↪ ι := (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
    let P : Packing (Fin n) B B := ⟨fun i => cell (e i).val, fun i => (e i).property,
      pack e e.injective⟩
    exact hn.not_ge (by simpa using P.card_le_area bp bp)
  let := Fintype.ofFinite ι
  let P : Packing ι B B := ⟨fun i => cell i.val, fun i => i.property, pack id Function.injective_id⟩
  let U := Icc (2 : ℝ) (B - 2) ×ˢ Icc (2 : ℝ) (B - 2)
  have cover : U ⊆ ⋃ i, (P.tile i).closedTile := by
    intro z hz
    let i := (⌊(q.coord z).1⌋, ⌊(q.coord z).2⌋)
    have mem : z ∈ (cell i).closedTile := by
      rw [UnitSquare.closedTile, mem_preimage, coords]
      change q.coord z ∈ (gridSquare i).closedTile
      rw [gridSquare_closed]
      exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
        Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have sub : (cell i).closedTile ⊆ rect B B := by
      intro w hw
      obtain ⟨⟨a,b⟩,c,d⟩ := hz
      obtain ⟨h₁,h₂⟩ := near_center _ _ mem
      obtain ⟨h₃,h₄⟩ := near_center _ _ hw
      rw [abs_lt] at h₁ h₂ h₃ h₄
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    exact mem_iUnion.mpr ⟨⟨i,sub⟩,mem⟩
  have vol := measure_mono (μ := volume) cover
  rw [P.volume_covered] at vol
  have a : (B - 2 - 2) * (B - 2 - 2) ≤ Fintype.card ι := by
    unfold U at vol
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul
      (by linarith : 0 ≤ B - 2 - 2)] at vol
    simpa [ENNReal.toReal_ofReal (mul_self_nonneg (B - 2 - 2))] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top _) vol
  apply Fits.of_family P.tile (by linarith only [a]) (fun _ => mem_singleton θ)
  · intro i z hz
    obtain ⟨⟨a,b⟩,c,d⟩ := P.openTile_subset i hz
    exact ⟨a,b,c,d⟩
  · exact fun i j _ hi hj => by_contra fun h => disjoint_left.mp (P.disjoint h) hi hj

end SquarePacking.WastedSpace.Staircase
