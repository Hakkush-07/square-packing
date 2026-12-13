module

public import SquarePacking.Finite.FineGrid.Table
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.SplitIfs

/-! # Cells of the fine field and its wall envelopes

All weights in this module are integers in units of $10^{-10}$.
-/

@[expose] public section
namespace SquarePacking.Finite.FineGrid

def scale : ℕ := 10 ^ 10

def supplementWeight : ℕ := 5600000

/-- Base weight at inward depths `i` and `j`. The tangential phase uses the cell
counted from the left (`x`) or bottom (`y`) of the board. -/
def baseWeight (i j x y : ℕ) : ℕ :=
  if hi : i < 116 then
    if hj : j < 116 then cornerWeight ⟨i, hi⟩ ⟨j, hj⟩
    else wallWeight ⟨i, hi⟩ (Fin.ofNat 16 (y - 116))
  else if hj : j < 116 then wallWeight ⟨j, hj⟩ (Fin.ofNat 16 (x - 116))
  else scale

/-- Number of ends within the supplement width of 140 cells along one axis. -/
def supplementCount (low high : ℕ) : ℕ :=
  (if low < 140 then 1 else 0) + (if high < 140 then 1 else 0)

theorem supplementCount_le_two (i j : ℕ) : supplementCount i j ≤ 2 := by
  unfold supplementCount
  split_ifs <;> decide

private theorem supplementCount_le_one {i j : ℕ} (far : 140 ≤ max i j) :
    supplementCount i j ≤ 1 := by
  unfold supplementCount
  split_ifs <;> omega

/-- Scaled density given the distances to all four walls in whole mesh cells. -/
def cellWeight (left right bottom top : ℕ) : ℕ :=
  baseWeight (min left right) (min bottom top) left bottom +
    supplementWeight * (supplementCount left right * supplementCount bottom top)

/-- The verifier takes the largest of the first 23 normal cells and allows for two
corner supplements. The contribution of one tangential cell to the integral also
has a factor of `1 / (16 * scale)`. -/
def envelopeWeight (normal : ℕ → ℕ) : ℕ :=
  (Finset.range 23).sup normal + supplementWeight * 2

/-- Tangential cell weights on the walls normal to the `x` and `y` axes, respectively.
The arguments are the distances in cells from the two ends of the wall. -/
def xWallWeight (low high : ℕ) : ℕ :=
  envelopeWeight fun i => baseWeight i (min low high) 0 low

def yWallWeight (low high : ℕ) : ℕ :=
  envelopeWeight fun j => baseWeight (min low high) j low 0

theorem cellWeight_le_xEnvelope {left right bottom top : ℕ}
    (near : min left right < 23) (far : 140 ≤ max left right) :
    cellWeight left right bottom top ≤
      envelopeWeight (fun i => baseWeight i (min bottom top) left bottom) := by
  unfold cellWeight envelopeWeight
  apply Nat.add_le_add (Finset.le_sup (f := fun i => baseWeight i (min bottom top) left bottom)
    (Finset.mem_range.mpr near))
  apply Nat.mul_le_mul_left
  simpa using Nat.mul_le_mul (supplementCount_le_one far) (supplementCount_le_two bottom top)

theorem cellWeight_le_yEnvelope {left right bottom top : ℕ}
    (near : min bottom top < 23) (far : 140 ≤ max bottom top) :
    cellWeight left right bottom top ≤
      envelopeWeight (fun j => baseWeight (min left right) j left bottom) := by
  unfold cellWeight envelopeWeight
  apply Nat.add_le_add (Finset.le_sup (f := fun j => baseWeight (min left right) j left bottom)
    (Finset.mem_range.mpr near))
  apply Nat.mul_le_mul_left
  simpa using Nat.mul_le_mul (supplementCount_le_two left right) (supplementCount_le_one far)

theorem cellWeight_le_xWallWeight {l r b t : ℕ} (hn : min l r < 23) (hf : 140 ≤ max l r) :
    cellWeight l r b t ≤ xWallWeight b t :=
  cellWeight_le_xEnvelope hn hf

theorem cellWeight_le_yWallWeight {l r b t : ℕ} (hn : min b t < 23) (hf : 140 ≤ max b t) :
    cellWeight l r b t ≤ yWallWeight l r :=
  cellWeight_le_yEnvelope hn hf

end SquarePacking.Finite.FineGrid
