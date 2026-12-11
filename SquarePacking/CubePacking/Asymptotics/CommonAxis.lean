module

public import SquarePacking.CubePacking.Asymptotics.ChordCount
public import SquarePacking.HypercubePacking.FaceSections
public import SquarePacking.Transport.GridPhase
import SquarePacking.CubePacking.Asymptotics.NormalTensor
import SquarePacking.HypercubePacking.WallNeighborhood

/-! # Deficiency and wasted volume with a common edge direction

If every tile has an edge along the same container axis, every nonempty open
chord in that direction has length one. Counting the chords over the actual
cross section gives a finite estimate for every side length. The cubes can
have different orientations about the common axis. -/

public section
noncomputable section

open MeasureTheory

namespace SquarePacking.HypercubePacking
namespace Packing

/-- The real-side chord count can use any of the three container directions. -/
theorem chord_count_in_direction {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (hs : 0 ≤ s)
    (a : Fin 3) :
    (n : ℝ) ≤ (⌊s⌋₊ : ℝ) * s ^ 2 +
      5 * ∑ i, (P.tile i).residualWidth a ((P.tile i).dominantNormal a) := by
  let Q : Packing 3 (Fin n) s := {
    tile := fun i => (P.tile i).inWallChart a 0
    contained := by
      intro i y hy
      rw [UnitCube.closedTile_inWallChart] at hy
      have h := P.contained i hy
      exact ⟨fun j => by simpa [wallChart] using h.1 (Equiv.swap 0 a j),
        fun j => by simpa [wallChart] using h.2 (Equiv.swap 0 a j)⟩
    disjoint := by
      intro i j hij
      simp only [UnitCube.openTile_inWallChart]
      exact (P.disjoint hij).preimage _ }
  simpa only [Q, UnitCube.residualWidth, UnitCube.dominantNormal,
    UnitCube.heightRow_zero_inWallChart] using Q.chord_count_at_side hs

/-- At side `s`, cubes with an edge in one common container direction fit at
most `⌊s⌋ s²` tiles. Different tiles may choose different intrinsic axes. -/
theorem card_le_of_common_axis {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (hs : 0 ≤ s)
    (a : Fin 3) (aligned : ∀ i, ∃ j, |(P.tile i).heightRow a j| = 1) :
    (n : ℝ) ≤ (⌊s⌋₊ : ℝ) * s ^ 2 := by
  have hz (i) : (P.tile i).residualWidth a ((P.tile i).dominantNormal a) = 0 := by
    obtain ⟨j, hj⟩ := aligned i
    have he := (P.tile i).le_dominantNormal a j
    rw [hj] at he
    have hm := (P.tile i).vanishes_off_axis (((P.tile i).abs_heightRow_le_one _ _).antisymm he)
    apply Finset.sum_eq_zero
    intro l hl
    simp [hm.2 l (Finset.mem_erase.mp hl).1]
  simpa only [hz, Finset.sum_const_zero, mul_zero, add_zero] using P.chord_count_in_direction hs a

/-- The uncovered volume is at least the fractional part of the side times
the area of one container face. -/
theorem waste_of_common_axis {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (hs : 0 ≤ s)
    (a : Fin 3) (aligned : ∀ i, ∃ j, |(P.tile i).heightRow a j| = 1) :
    s ^ 2 * (s - ⌊s⌋₊) ≤ volume.real P.uncovered := by
  rw [P.volumeReal_uncovered hs, Fintype.card_fin]
  linarith only [P.card_le_of_common_axis hs a aligned]

/-- At half-integer sides a common edge direction forces quadratic waste. -/
theorem halfInteger_waste_of_common_axis {n k : ℕ} (P : Packing 3 (Fin n) (halfSide k))
    (a : Fin 3) (aligned : ∀ i, ∃ j, |(P.tile i).heightRow a j| = 1) :
    (halfSide k) ^ 2 / 2 ≤ volume.real P.uncovered := by
  have hs : 0 ≤ halfSide k := by unfold halfSide; positivity
  have hf : ⌊halfSide k⌋₊ = k := (Nat.floor_eq_iff hs).mpr
    ⟨by unfold halfSide; linarith, by unfold halfSide; linarith⟩
  have hh := P.waste_of_common_axis hs a aligned
  rw [hf, show halfSide k - (k : ℝ) = 1 / 2 by unfold halfSide; ring] at hh
  linarith only [hh]

/-- Shrinking a side-`k` grid while retaining one common container direction
requires at least `k²` deletions. -/
theorem strict_count_of_common_axis {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    (hs : 0 ≤ s) (hsk : s < k) (a : Fin 3)
    (aligned : ∀ i, ∃ j, |(P.tile i).heightRow a j| = 1) : n ≤ (k - 1) * k ^ 2 := by
  have hf : ⌊s⌋₊ < k := by exact_mod_cast (Nat.floor_le hs).trans_lt hsk
  have hfk : (⌊s⌋₊ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show ⌊s⌋₊ ≤ k - 1 by omega)
  have H := (P.card_le_of_common_axis hs a aligned).trans
    (mul_le_mul hfk (pow_le_pow_left₀ hs hsk.le 2) (sq_nonneg s) (Nat.cast_nonneg _))
  exact_mod_cast H

end Packing
end SquarePacking.HypercubePacking
