module

public import SquarePacking.CubePacking.Basic
import SquarePacking.HypercubePacking.Deficiency
import Mathlib.Data.Nat.Find

/-! # Minimum side length and the deletion threshold for cubes

The cubic packing model specializes the orthogonal-frame model to dimension three.
Keep the cubic names and unfolding rules here and reuse the general threshold proofs.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking

def feasibleSides (n : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ Nonempty (Packing (Fin n) x)}

/-- The infimum of the side lengths that admit a packing of `n` unit cubes. -/
def minimumSide (n : ℕ) : ℝ := sInf (feasibleSides n)

theorem integer_mem_feasibleSides {n k : ℕ} (h : n ≤ k ^ 3) :
    (k : ℝ) ∈ feasibleSides n :=
  HypercubePacking.integer_mem_feasibleSides (d := 3) h

theorem minimumSide_lt_iff {n : ℕ} {k : ℝ} :
    minimumSide n < k ↔ ∃ x ∈ feasibleSides n, x < k :=
  HypercubePacking.minimumSide_lt_iff (d := 3)

theorem minimumSide_mono : Monotone minimumSide :=
  HypercubePacking.minimumSide_mono (d := 3)

@[simp] theorem minimumSide_cube (k : ℕ) : minimumSide (k ^ 3) = k :=
  HypercubePacking.minimumSide_pow (d := 3) k

@[simp] theorem minimumSide_zero : minimumSide 0 = 0 :=
  HypercubePacking.minimumSide_zero (d := 3)

/-- Largest number of unit cubes that fit strictly below the integer side length. -/
def strictPackingNumber (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => minimumSide n < k) (k ^ 3)

theorem strictPackingNumber_le_cube (k : ℕ) : strictPackingNumber k ≤ k ^ 3 :=
  HypercubePacking.strictPackingNumber_le_pow 3 k

theorem minimumSide_strictPackingNumber {k : ℕ} (hk : 0 < k) :
    minimumSide (strictPackingNumber k) < k :=
  HypercubePacking.minimumSide_strictPackingNumber (d := 3) hk

theorem minimumSide_eq_integer_iff {n k : ℕ} (hk : 0 < k) (hn : n ≤ k ^ 3) :
    minimumSide n = k ↔ strictPackingNumber k < n :=
  HypercubePacking.minimumSide_eq_integer_iff (d := 3) hk hn

/-- Minimum number of deletions that permits a strict compression, for positive `k`. -/
def packingDeficiency (k : ℕ) : ℕ := k ^ 3 - strictPackingNumber k

/-- Largest number of deletions for which the remaining cubes still require side `k`.
The characterization by minimum side is `le_cStar_iff`. -/
def cStar (k : ℕ) : ℕ := packingDeficiency k - 1

theorem packingDeficiency_eq_cStar_add_one {k : ℕ} (hk : 0 < k) :
    packingDeficiency k = cStar k + 1 :=
  HypercubePacking.packingDeficiency_eq_cStar_add_one (d := 3) hk

theorem le_cStar_iff {k c : ℕ} (hk : 0 < k) (hc : c ≤ k ^ 3) :
    c ≤ cStar k ↔ minimumSide (k ^ 3 - c) = k :=
  HypercubePacking.le_cStar_iff (d := 3) hk hc

end SquarePacking.CubePacking
